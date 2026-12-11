#pragma once

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <numeric>
#include <stdexcept>
#include <vector>

namespace mikan {

using Vertex = std::size_t;
using EdgeId = std::size_t;
using Weight = std::int64_t;

struct Edge {
    Vertex from;
    Vertex to;
    Weight weight;
};

// Non-owning contiguous edge-ID range. Empty ranges carry no pointer, avoiding
// pointer arithmetic on a null data() value.
class EdgeIdRange {
public:
    EdgeIdRange() = default;

    EdgeIdRange(const EdgeId* first, std::size_t size)
        : first_(first), size_(size) {}

    [[nodiscard]] const EdgeId* begin() const noexcept {
        return first_;
    }

    [[nodiscard]] const EdgeId* end() const noexcept {
        return size_ == 0 ? first_ : first_ + size_;
    }

    [[nodiscard]] std::size_t size() const noexcept {
        return size_;
    }

    [[nodiscard]] bool empty() const noexcept {
        return size_ == 0;
    }

private:
    const EdgeId* first_ = nullptr;
    std::size_t size_ = 0;
};

// Directed multigraph with stable, zero-based edge IDs.
//
// The declared vertex universe can be much larger than the stored graph:
// adjacency is indexed only for tails that actually have outgoing edges.
// Building that immutable read index costs O(m log m), which is
// m^(1+o(1)), and its storage is O(m), independent of vertex_count().
class DirectedGraph {
public:
    explicit DirectedGraph(std::size_t vertex_count)
        : vertex_count_(vertex_count) {}

    [[nodiscard]] std::size_t vertex_count() const noexcept {
        return vertex_count_;
    }

    [[nodiscard]] std::size_t edge_count() const noexcept {
        return edges_.size();
    }

    EdgeId add_edge(Vertex from, Vertex to, Weight weight) {
        validate_vertex(from);
        validate_vertex(to);

        const EdgeId id = edges_.size();
        edges_.push_back({from, to, weight});
        indexed_ = false;
        return id;
    }

    [[nodiscard]] const Edge& edge(EdgeId id) const {
        if (id >= edges_.size()) {
            throw std::out_of_range("edge ID is outside the graph");
        }
        return edges_[id];
    }

    [[nodiscard]] const std::vector<Edge>& edges() const noexcept {
        return edges_;
    }

    // Builds the sparse read index eagerly. Solvers call outgoing_edges()
    // lazily, but benchmarks can use this to keep graph-index construction
    // outside all timed regions. Lazy construction is not synchronized; call
    // this once before concurrent const reads of the same graph.
    void prepare_adjacency() const {
        ensure_index();
    }

    [[nodiscard]] EdgeIdRange outgoing_edges(Vertex vertex) const {
        validate_vertex(vertex);
        ensure_index();
        const auto found = std::lower_bound(
            outgoing_ranges_.begin(), outgoing_ranges_.end(), vertex,
            [](const OutgoingRange& range, Vertex candidate) {
                return range.vertex < candidate;
            });
        if (found == outgoing_ranges_.end() || found->vertex != vertex) {
            return {};
        }
        return EdgeIdRange(outgoing_.data() + found->begin,
                           found->end - found->begin);
    }

private:
    struct OutgoingRange {
        Vertex vertex;
        std::size_t begin;
        std::size_t end;
    };

    void validate_vertex(Vertex vertex) const {
        if (vertex >= vertex_count()) {
            throw std::out_of_range("vertex is outside the graph");
        }
    }

    void ensure_index() const {
        if (indexed_) {
            return;
        }
        outgoing_.resize(edges_.size());
        if (vertex_count_ <= edges_.size()) {
            // The tail histogram fits the input's space budget. Scatter in
            // input order so parallel arcs retain their original edge IDs.
            std::vector<EdgeId> cursor(vertex_count_, 0);
            for (const auto& edge : edges_) ++cursor[edge.from];
            EdgeId offset = 0;
            for (auto& count : cursor) {
                const auto row_size = count;
                count = offset;
                offset += row_size;
            }
            for (EdgeId id = 0; id < edges_.size(); ++id)
                outgoing_[cursor[edges_[id].from]++] = id;
        } else if (sizeof(EdgeId) >= sizeof(std::uint64_t) &&
            vertex_count_ <= UINT32_MAX && edges_.size() <= UINT32_MAX) {
            // Sort (tail, edge ID) lexicographically in the index buffer itself.
            for (EdgeId id = 0; id < edges_.size(); ++id)
                outgoing_[id] = (std::uint64_t{edges_[id].from} << 32) | id;
            std::sort(outgoing_.begin(), outgoing_.end());
            for (auto& key : outgoing_)
                key = static_cast<std::uint32_t>(key);
        } else {
            std::iota(outgoing_.begin(), outgoing_.end(), EdgeId{0});
            std::sort(
                outgoing_.begin(), outgoing_.end(),
                [&](EdgeId left, EdgeId right) {
                    return edges_[left].from == edges_[right].from
                               ? left < right : edges_[left].from < edges_[right].from;
                });
        }

        outgoing_ranges_.clear();
        for (std::size_t begin = 0; begin < outgoing_.size();) {
            std::size_t end = begin + 1;
            const Vertex vertex = edges_[outgoing_[begin]].from;
            while (end < outgoing_.size() &&
                   edges_[outgoing_[end]].from == vertex) {
                ++end;
            }
            outgoing_ranges_.push_back({vertex, begin, end});
            begin = end;
        }
        indexed_ = true;
    }

    std::size_t vertex_count_;
    std::vector<Edge> edges_;
    mutable std::vector<EdgeId> outgoing_;
    mutable std::vector<OutgoingRange> outgoing_ranges_;
    mutable bool indexed_ = true;
};

}  // namespace mikan
