#pragma once

#include <cmath>
#include <cstddef>
#include <stdexcept>
#include <vector>

namespace albf {

using Vertex = std::size_t;
using EdgeId = std::size_t;

struct Edge {
    Vertex from;
    Vertex to;
    double weight;
};

// A directed, weighted multigraph. Edge IDs are stable for the lifetime of the
// graph and index the flat edge array returned by edges(). Self-loops and
// parallel edges are intentionally supported.
//
// Infinite and NaN edge weights are rejected. Besides giving every algorithm a
// common input contract, this leaves +/-infinity available for SSSP result
// semantics (unreachable and negative-cycle-affected, respectively).
class DirectedGraph {
public:
    explicit DirectedGraph(std::size_t vertex_count)
        : outgoing_(vertex_count), incoming_(vertex_count) {}

    [[nodiscard]] std::size_t vertex_count() const noexcept {
        return outgoing_.size();
    }

    [[nodiscard]] std::size_t edge_count() const noexcept {
        return edges_.size();
    }

    void reserve_edges(std::size_t edge_count) {
        edges_.reserve(edge_count);
    }

    EdgeId add_edge(Vertex from, Vertex to, double weight) {
        validate_vertex(from);
        validate_vertex(to);
        if (!std::isfinite(weight)) {
            throw std::invalid_argument("edge weight must be finite");
        }

        const EdgeId id = edges_.size();
        edges_.push_back(Edge{from, to, weight});
        outgoing_[from].push_back(id);
        incoming_[to].push_back(id);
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

    [[nodiscard]] const std::vector<EdgeId>& outgoing_edges(Vertex vertex) const {
        validate_vertex(vertex);
        return outgoing_[vertex];
    }

    [[nodiscard]] const std::vector<EdgeId>& incoming_edges(Vertex vertex) const {
        validate_vertex(vertex);
        return incoming_[vertex];
    }

private:
    void validate_vertex(Vertex vertex) const {
        if (vertex >= vertex_count()) {
            throw std::out_of_range("vertex is outside the graph");
        }
    }

    std::vector<Edge> edges_;
    std::vector<std::vector<EdgeId>> outgoing_;
    std::vector<std::vector<EdgeId>> incoming_;
};

}  // namespace albf
