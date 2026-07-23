#pragma once

#include <cstddef>
#include <cstdint>
#include <stdexcept>
#include <vector>

namespace albf {

using Vertex = std::size_t;
using EdgeId = std::size_t;
using Weight = std::int64_t;

struct Edge {
    Vertex from;
    Vertex to;
    Weight weight;
};

// Directed multigraph with stable, zero-based edge IDs.
class DirectedGraph {
public:
    explicit DirectedGraph(std::size_t vertex_count)
        : outgoing_(vertex_count) {}

    [[nodiscard]] std::size_t vertex_count() const noexcept {
        return outgoing_.size();
    }

    [[nodiscard]] std::size_t edge_count() const noexcept {
        return edges_.size();
    }

    EdgeId add_edge(Vertex from, Vertex to, Weight weight) {
        validate_vertex(from);
        validate_vertex(to);

        const EdgeId id = edges_.size();
        edges_.push_back({from, to, weight});
        outgoing_[from].push_back(id);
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

    [[nodiscard]] const std::vector<EdgeId>& outgoing_edges(
        Vertex vertex) const {
        validate_vertex(vertex);
        return outgoing_[vertex];
    }

private:
    void validate_vertex(Vertex vertex) const {
        if (vertex >= vertex_count()) {
            throw std::out_of_range("vertex is outside the graph");
        }
    }

    std::vector<Edge> edges_;
    std::vector<std::vector<EdgeId>> outgoing_;
};

}  // namespace albf
