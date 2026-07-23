#include "albf/invariant.hpp"
#include "albf/theorem_normalize.hpp"

#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {

void require(bool condition, const std::string& message) {
    if (!condition) {
        throw std::runtime_error(message);
    }
}

albf::TheoremEdgeId add_edge_with_signature(
    albf::TheoremGraph& graph, albf::TheoremVertexId from,
    albf::TheoremVertexId to, double weight,
    const albf::CanonicalSignature& signature,
    albf::TheoremEdgeRole role = albf::TheoremEdgeRole::Real) {
    albf::TheoremEdgeSpec spec;
    spec.from = from;
    spec.to = to;
    spec.weight = weight;
    spec.role = role;
    spec.canonical_signature = signature;
    return graph.add_edge(std::move(spec));
}

albf::TheoremEdgeId add_represented_edge(
    albf::TheoremGraph& graph, albf::TheoremVertexId from,
    albf::TheoremVertexId to, double weight,
    const std::vector<albf::TheoremEdgeId>& path,
    albf::TheoremEdgeRole role = albf::TheoremEdgeRole::Real) {
    return add_edge_with_signature(
        graph, from, to, weight,
        graph.canonical_signature_of_path(path), role);
}

void test_macro_prune_and_higher_tree_propagation() {
    albf::TheoremGraph graph;
    const auto r = graph.add_original_vertex();
    const auto r_head = graph.add_original_vertex();
    const auto p = graph.add_original_vertex();
    const auto w = graph.add_original_vertex();
    const auto z = graph.add_original_vertex();
    const auto q = graph.add_original_vertex();
    const auto q_head = graph.add_original_vertex();
    const auto low_steiner = graph.add_steiner_vertex(1);
    const auto high_steiner = graph.add_steiner_vertex(2);

    const auto low_negative = graph.add_edge(r, r_head, -5.0);
    const auto r_head_p = graph.add_edge(r_head, p, 3.0);
    const auto p_w = graph.add_edge(p, w, 4.0);
    const auto w_z = graph.add_edge(w, z, 4.0);

    const auto high_negative = graph.add_edge(q, q_head, -10.0);
    const auto q_head_low = graph.add_edge(q_head, low_steiner, 5.0);

    // The initial low tree distance to w is 2, so Delta=1 gives the
    // nonnegative boundary edge of weight 3.
    const auto low_boundary = add_represented_edge(
        graph, low_steiner, w, 3.0,
        {low_negative, r_head_p, p_w});
    // The high tree path q -> ... -> z has weight 2.
    const auto high_boundary = add_represented_edge(
        graph, high_steiner, z, 2.0,
        {high_negative, q_head_low, low_boundary, w_z});

    const albf::VersionedNormalizationResult normalized =
        albf::normalize_current_negative_search_edges(graph);
    require(!graph.edge(low_negative).active &&
                !graph.edge(high_negative).active,
            "test setup did not create inactive negative macros");

    albf::MaintainInvariant invariant(graph);
    invariant.register_stable_negative_macros(
        normalized.stars[0].replaced_edges);
    invariant.register_stable_negative_macros(
        normalized.stars[1].replaced_edges);

    albf::InvariantTreeSpec low;
    low.direction = albf::InvariantTreeDirection::Out;
    low.level = 1;
    low.root = r;
    low.steiner = low_steiner;
    low.delta = 1.0;
    low.negative_head = r_head;
    low.tree_edges = {low_negative, r_head_p, p_w};
    low.boundary_shortcuts = {{w, low_boundary}};
    low.stable_negative_macros = {low_negative};
    const albf::InvariantTreeId low_tree =
        invariant.insert_tree(std::move(low));

    albf::InvariantTreeSpec high;
    high.direction = albf::InvariantTreeDirection::Out;
    high.level = 2;
    high.root = q;
    high.steiner = high_steiner;
    high.delta = 0.0;
    high.negative_head = q_head;
    high.tree_edges = {high_negative, q_head_low, low_boundary, w_z};
    high.boundary_shortcuts = {{z, high_boundary}};
    high.stable_negative_macros = {high_negative};
    const albf::InvariantTreeId high_tree =
        invariant.insert_tree(std::move(high));

    require(invariant.edge_users(low_boundary).size() == 1,
            "reverse dependency did not record the higher-tree use");

    std::vector<double> potential(graph.vertex_count(), 0.0);
    potential[low_steiner] = 2.0;
    const albf::MaintainInvariantStats first =
        invariant.reweight_and_maintain(potential);

    require(first.created_boundary_edges == 1 &&
                first.retired_boundary_edges == 1 &&
                first.repaired_occurrences == 1,
            "reweight did not prune and propagate exactly one shortcut");
    require(invariant.contains_vertex(low_tree, p) &&
                !invariant.contains_vertex(low_tree, w),
            "low tree was not pruned at the first crossing vertex");
    const auto low_p = invariant.find_node(low_tree, p);
    require(low_p.has_value() && low_p->boundary_shortcut.has_value(),
            "pruned frontier did not receive a boundary shortcut");
    const auto replacement = graph.edge(low_boundary).replacement;
    const auto resolved_low_boundary =
        graph.resolve_to_active_edges(low_boundary);
    require(!graph.edge(low_boundary).active && replacement.size() == 2 &&
                replacement.front() == *low_p->boundary_shortcut &&
                resolved_low_boundary.size() == 2 &&
                resolved_low_boundary.front() == *low_p->boundary_shortcut &&
                resolved_low_boundary.back() == p_w,
            "old boundary was not replaced by frontier plus suffix");

    // The higher tree must expand the retired low shortcut, while retaining
    // its inactive negative root edge as a macro rather than materializing
    // either normalization gadget.
    require(invariant.contains_vertex(high_tree, p),
            "higher tree did not splice the replacement's middle vertex");
    const auto high_p = invariant.find_node(high_tree, p);
    const auto high_w = invariant.find_node(high_tree, w);
    require(high_p.has_value() && high_w.has_value() &&
                high_p->parent_edge == low_p->boundary_shortcut &&
                high_w->parent_edge == p_w,
            "higher tree installed the propagated path incorrectly");
    require(invariant.find_node(high_tree, q_head)->parent_edge ==
                high_negative &&
                invariant.edge_users(high_negative).size() == 1,
            "stable negative macro was unexpectedly expanded");
    require(invariant.edge_users(low_boundary).empty(),
            "retired shortcut retained a live tree occurrence");

    // A later valid potential moves only the high Steiner potential.  The
    // newly materialized p is now the high tree's first threshold crossing;
    // pruning it must replace the original high boundary by a three-edge
    // nonnegative path.
    std::vector<double> second_potential(graph.vertex_count(), 0.0);
    second_potential[high_steiner] = 6.0;
    const albf::MaintainInvariantStats second =
        invariant.reweight_and_maintain(second_potential);
    require(second.created_boundary_edges == 1 &&
                second.retired_boundary_edges == 1 &&
                second.pruned_tree_nodes == 2,
            "second-level pruning statistics are incorrect: created=" +
                std::to_string(second.created_boundary_edges) +
                " retired=" +
                std::to_string(second.retired_boundary_edges) +
                " pruned=" + std::to_string(second.pruned_tree_nodes));
    require(invariant.contains_vertex(high_tree, p) &&
                !invariant.contains_vertex(high_tree, w) &&
                !invariant.contains_vertex(high_tree, z),
            "higher tree did not prune its propagated suffix");
    require(!graph.edge(high_boundary).active &&
                graph.resolve_to_active_edges(high_boundary).size() == 3,
            "higher boundary replacement did not resolve to its active path");

    invariant.validate_or_throw();

    // Recursive layered instances need an independent copy of the complete
    // live maintenance forest.  A snapshot must therefore be accepted by a
    // fresh data structure over a graph with the same stable IDs, including
    // pruned trees and inactive stable negative macros.
    const std::vector<albf::InvariantTreeSpec> snapshot =
        invariant.snapshot_tree_specs();
    require(snapshot.size() == 2,
            "maintenance snapshot lost a live tree");
    albf::TheoremGraph cloned_graph = graph;
    albf::MaintainInvariant cloned(cloned_graph);
    for (const albf::InvariantTreeSpec& spec : snapshot) {
        static_cast<void>(cloned.insert_tree(spec));
    }
    require(cloned.tree_count() == invariant.tree_count() &&
                cloned.contains_vertex(low_tree, p) &&
                !cloned.contains_vertex(low_tree, w) &&
                cloned.contains_vertex(high_tree, p) &&
                !cloned.contains_vertex(high_tree, z),
            "maintenance snapshot did not reconstruct the live forest");
    cloned.validate_or_throw();
}

void test_invalid_potential_is_rejected_before_mutation() {
    albf::TheoremGraph graph;
    const auto u = graph.add_original_vertex();
    const auto v = graph.add_original_vertex();
    const auto edge = graph.add_edge(u, v, 1.0);
    albf::MaintainInvariant invariant(graph);

    std::vector<double> potential(graph.vertex_count(), 0.0);
    potential[v] = 2.0;
    bool threw = false;
    try {
        static_cast<void>(invariant.reweight_and_maintain(potential));
    } catch (const std::invalid_argument&) {
        threw = true;
    }
    require(threw && graph.edge(edge).weight == 1.0,
            "invalid potential mutated the graph before rejection");
}

void test_in_tree_prunes_in_forward_edge_order() {
    albf::TheoremGraph graph;
    const auto root = graph.add_original_vertex();
    const auto p = graph.add_original_vertex();
    const auto u = graph.add_original_vertex();
    const auto steiner = graph.add_steiner_vertex(1);
    const auto p_root = graph.add_edge(p, root, 1.0);
    const auto u_p = graph.add_edge(u, p, 2.0);
    const auto old_boundary = add_represented_edge(
        graph, u, steiner, 1.0, {u_p, p_root});

    albf::MaintainInvariant invariant(graph);
    albf::InvariantTreeSpec tree;
    tree.direction = albf::InvariantTreeDirection::In;
    tree.level = 1;
    tree.root = root;
    tree.steiner = steiner;
    tree.delta = 2.0;
    tree.tree_edges = {u_p, p_root};  // deliberately not root-first
    tree.boundary_shortcuts = {{u, old_boundary}};
    const auto tree_id = invariant.insert_tree(std::move(tree));

    std::vector<double> potential(graph.vertex_count(), 0.0);
    potential[p] = 2.0;
    const auto stats = invariant.reweight_and_maintain(potential);
    require(stats.created_boundary_edges == 1 &&
                stats.retired_boundary_edges == 1 &&
                stats.pruned_tree_nodes == 1,
            "incoming tree did not prune its first crossing");
    require(invariant.contains_vertex(tree_id, p) &&
                !invariant.contains_vertex(tree_id, u),
            "incoming tree pruned the wrong vertices");
    const auto frontier = invariant.find_node(tree_id, p);
    require(frontier.has_value() &&
                frontier->boundary_shortcut.has_value(),
            "incoming frontier has no new shortcut");
    const auto& replacement = graph.edge(old_boundary).replacement;
    const auto resolved = graph.resolve_to_active_edges(old_boundary);
    require(replacement.size() == 2 && resolved.size() == 2 &&
                resolved[0] == u_p &&
                resolved[1] == *frontier->boundary_shortcut,
            "incoming shortcut replacement is not suffix then frontier");
    invariant.validate_or_throw();
}

void test_long_replacement_chain_uses_bounded_resolution_storage() {
    // The final missing leaf makes maintenance stop immediately after
    // resolution, so this fixture isolates replacement-DAG traversal from a
    // later deep maintained-tree walk.  The old recursive memoizer retained
    // every flattened prefix: this length would require more than 134
    // million cached edge IDs.  The iterative resolver retains only the
    // requested top-level expansion.
    constexpr std::size_t chain_length = 16384;
    albf::TheoremGraph graph;
    graph.reserve_vertices(chain_length + 2);
    graph.reserve_edges(2 * chain_length);

    std::vector<albf::TheoremVertexId> vertices;
    vertices.reserve(chain_length + 1);
    for (std::size_t index = 0; index <= chain_length; ++index) {
        vertices.push_back(graph.add_original_vertex());
    }
    const auto steiner = graph.add_steiner_vertex(1);

    std::vector<albf::TheoremEdgeId> physical;
    std::vector<albf::TheoremEdgeId> macros;
    physical.reserve(chain_length);
    macros.reserve(chain_length);
    albf::CanonicalSignature prefix_signature =
        albf::canonical_zero_signature();
    for (std::size_t index = 0; index < chain_length; ++index) {
        physical.push_back(
            graph.add_edge(vertices[index], vertices[index + 1], 1.0));
        prefix_signature = albf::canonical_signature_add(
            prefix_signature,
            graph.edge(physical.back()).canonical_signature);
        macros.push_back(add_edge_with_signature(
            graph, vertices.front(), vertices[index + 1],
            static_cast<double>(index + 1), prefix_signature));
    }

    // Install the logical top edge while it is active, then retire the
    // complete prefix chain in one validated transaction.
    albf::MaintainInvariant invariant(graph, false);
    albf::InvariantTreeSpec tree;
    tree.direction = albf::InvariantTreeDirection::Out;
    tree.level = 1;
    tree.root = vertices.front();
    tree.steiner = steiner;
    tree.delta = 0.0;
    tree.tree_edges = {macros.back()};
    static_cast<void>(invariant.insert_tree(std::move(tree)));

    std::vector<albf::TheoremEdgeReplacementRequest> replacements;
    replacements.reserve(chain_length);
    replacements.push_back(
        albf::TheoremEdgeReplacementRequest{macros.front(),
                                            {physical.front()}});
    for (std::size_t index = 1; index < chain_length; ++index) {
        replacements.push_back(albf::TheoremEdgeReplacementRequest{
            macros[index], {macros[index - 1], physical[index]}});
    }
    graph.replace_edges_batch(std::move(replacements));

    // Corrupt only the final dependency after the otherwise-valid batch.
    // Resolution must traverse the whole long prefix iteratively and report
    // the missing replacement without partially repairing the tree.
    graph.deactivate_edge(physical.back());
    bool threw = false;
    try {
        static_cast<void>(invariant.maintain());
    } catch (const std::logic_error&) {
        threw = true;
    }
    require(threw,
            "long replacement chain did not report its missing leaf");
    require(invariant.edge_users(macros.back()).size() == 1,
            "failed long-chain resolution partially repaired the tree");
}

void test_many_logical_roots_share_one_replacement_suffix() {
    // In graph orientation every logical child-to-root edge has the same
    // long suffix.  An in-tree traverses replacements in reverse, so that
    // suffix is the already-present root-to-junction tree prefix.  Flattening
    // it separately for every logical root takes Theta(branches * depth) time
    // and storage although the graph, tree, and completed repair are all only
    // Theta(branches + depth).
    constexpr std::size_t depth = 2048;
    constexpr std::size_t branches = 2048;
    albf::TheoremGraph graph;
    graph.reserve_vertices(depth + branches + 2);
    graph.reserve_edges(2 * depth + 2 * branches + 1);

    std::vector<albf::TheoremVertexId> trunk;
    trunk.reserve(depth + 1);
    for (std::size_t index = 0; index <= depth; ++index) {
        trunk.push_back(graph.add_original_vertex());
    }
    const auto steiner = graph.add_steiner_vertex(1);

    // Edges point toward trunk.front(), as required by an in-tree.
    std::vector<albf::TheoremEdgeId> trunk_edges;
    trunk_edges.reserve(depth);
    for (std::size_t index = 0; index < depth; ++index) {
        trunk_edges.push_back(
            graph.add_edge(trunk[index + 1], trunk[index], 1.0));
    }
    const auto suffix = add_represented_edge(
        graph, trunk.back(), trunk.front(), static_cast<double>(depth),
        trunk_edges);

    std::vector<albf::TheoremVertexId> leaves;
    std::vector<albf::TheoremEdgeId> leaf_to_junction;
    std::vector<albf::TheoremEdgeId> logical;
    leaves.reserve(branches);
    leaf_to_junction.reserve(branches);
    logical.reserve(branches);
    for (std::size_t index = 0; index < branches; ++index) {
        const auto leaf = graph.add_original_vertex();
        leaves.push_back(leaf);
        leaf_to_junction.push_back(
            graph.add_edge(leaf, trunk.back(), 1.0));
        logical.push_back(add_represented_edge(
            graph, leaf, trunk.front(), static_cast<double>(depth + 1),
            {leaf_to_junction.back(), suffix}));
    }

    albf::MaintainInvariant invariant(graph, false);
    albf::InvariantTreeSpec tree;
    tree.direction = albf::InvariantTreeDirection::In;
    tree.level = 1;
    tree.root = trunk.front();
    tree.steiner = steiner;
    tree.delta = static_cast<double>(depth + 2);
    tree.tree_edges = trunk_edges;
    tree.tree_edges.insert(tree.tree_edges.end(), logical.begin(),
                           logical.end());
    const auto tree_id = invariant.insert_tree(std::move(tree));

    std::vector<albf::TheoremEdgeReplacementRequest> replacements;
    replacements.reserve(branches + 1);
    std::vector<albf::TheoremEdgeId> flattened_suffix;
    flattened_suffix.reserve(depth);
    for (auto edge = trunk_edges.rbegin(); edge != trunk_edges.rend();
         ++edge) {
        flattened_suffix.push_back(*edge);
    }
    replacements.push_back(
        albf::TheoremEdgeReplacementRequest{suffix,
                                            std::move(flattened_suffix)});
    for (std::size_t index = 0; index < branches; ++index) {
        replacements.push_back(albf::TheoremEdgeReplacementRequest{
            logical[index], {leaf_to_junction[index], suffix}});
    }
    graph.replace_edges_batch(std::move(replacements));

    const albf::MaintainInvariantStats stats = invariant.maintain();
    require(stats.repaired_occurrences == branches &&
                stats.inserted_tree_nodes == 0,
            "shared-suffix repair changed the wrong number of occurrences");

    // Closure validation scans the suffix once; streamed repair scans it
    // once more and then uses one O(1) segment jump per remaining root.
    const std::size_t linear_bound = 8 * (depth + branches);
    require(stats.replacement_dag_arcs_examined <= linear_bound,
            "shared replacement suffix was expanded independently per root: " +
                std::to_string(stats.replacement_dag_arcs_examined));
    for (std::size_t index = 0; index < branches; ++index) {
        const auto leaf = invariant.find_node(tree_id, leaves[index]);
        require(leaf.has_value() &&
                    leaf->parent_edge == leaf_to_junction[index],
                "shared-suffix repair attached a leaf incorrectly");
    }
    invariant.validate_or_throw();
}

void test_stable_macro_batch_counts_shared_dag_once() {
    constexpr std::size_t depth = 1024;
    constexpr std::size_t roots = 1024;
    albf::TheoremGraph graph;
    graph.reserve_vertices(depth + roots + 1);
    graph.reserve_edges(depth + 2 * roots + 1);

    std::vector<albf::TheoremVertexId> path;
    path.reserve(depth + 1);
    for (std::size_t index = 0; index <= depth; ++index) {
        path.push_back(graph.add_original_vertex());
    }
    std::vector<albf::TheoremEdgeId> physical;
    physical.reserve(depth);
    physical.push_back(graph.add_edge(path[0], path[1], -1.0));
    for (std::size_t index = 1; index < depth; ++index) {
        physical.push_back(
            graph.add_edge(path[index], path[index + 1], 0.0));
    }
    const auto shared_suffix = add_represented_edge(
        graph, path.front(), path.back(), -1.0, physical);

    std::vector<albf::TheoremEdgeId> logical;
    std::vector<albf::TheoremEdgeReplacementRequest> replacements;
    logical.reserve(roots);
    replacements.reserve(roots + 1);
    replacements.push_back(
        albf::TheoremEdgeReplacementRequest{shared_suffix, physical});
    for (std::size_t index = 0; index < roots; ++index) {
        const auto start = graph.add_original_vertex();
        const auto prefix = graph.add_edge(start, path.front(), 0.0);
        const auto root = add_represented_edge(
            graph, start, path.back(), -1.0,
            {prefix, shared_suffix});
        logical.push_back(root);
        replacements.push_back(albf::TheoremEdgeReplacementRequest{
            root, {prefix, shared_suffix}});
    }
    graph.replace_edges_batch(std::move(replacements));

    albf::MaintainInvariant invariant(graph, false);
    invariant.register_stable_negative_macros(logical);
    // Repeated snapshot/import registration must be a no-op rather than a
    // second traversal of every flattened root path.
    invariant.register_stable_negative_macros(logical);

    albf::TheoremGraph bad;
    const auto a = bad.add_original_vertex();
    const auto b = bad.add_original_vertex();
    const auto c = bad.add_original_vertex();
    const auto d = bad.add_original_vertex();
    const auto ab = bad.add_edge(a, b, -1.0);
    const auto bc = bad.add_edge(b, c, -1.0);
    const auto cd = bad.add_edge(c, d, 1.0);
    const auto two_hop_macro = add_represented_edge(
        bad, a, d, -1.0, {ab, bc, cd});
    bad.replace_edge(two_hop_macro, {ab, bc, cd});
    albf::MaintainInvariant bad_invariant(bad, false);
    bool rejected = false;
    try {
        bad_invariant.register_stable_negative_macro(two_hop_macro);
    } catch (const std::invalid_argument&) {
        rejected = true;
    }
    require(rejected,
            "stable macro batch accepted two active negative hops");

    // A historical negative root can become nonnegative after reweighting.
    // Its logical record remains the tree's atomic root, while the refreshed
    // hop classes of its equal-weight replacement contain no negative hop.
    albf::TheoremGraph neutralized;
    const auto n0 = neutralized.add_original_vertex();
    const auto n1 = neutralized.add_original_vertex();
    const auto n2 = neutralized.add_original_vertex();
    const auto n01 = neutralized.add_edge(n0, n1, 0.0);
    const auto n12 = neutralized.add_edge(n1, n2, 1.0);
    const auto neutralized_macro = add_represented_edge(
        neutralized, n0, n2, 1.0, {n01, n12});
    neutralized.replace_edge(neutralized_macro, {n01, n12});
    neutralized.reclassify_edge(
        neutralized_macro, albf::NegativeHopClass::Negative);
    albf::MaintainInvariant neutralized_invariant(neutralized, false);
    neutralized_invariant.register_stable_negative_macro(
        neutralized_macro);

    // Zero classified negative hops cannot represent a logical macro whose
    // current weight is still negative.  Reclassify the physical leaf only to
    // isolate this registration precondition from sign-derived defaults.
    albf::TheoremGraph missing_hop;
    const auto m0 = missing_hop.add_original_vertex();
    const auto m1 = missing_hop.add_original_vertex();
    const auto negative_leaf = missing_hop.add_edge(m0, m1, -1.0);
    const auto still_negative_macro = add_represented_edge(
        missing_hop, m0, m1, -1.0, {negative_leaf});
    missing_hop.replace_edge(still_negative_macro, {negative_leaf});
    missing_hop.reclassify_edge(
        negative_leaf, albf::NegativeHopClass::Nonnegative);
    albf::MaintainInvariant missing_hop_invariant(missing_hop, false);
    rejected = false;
    try {
        missing_hop_invariant.register_stable_negative_macro(
            still_negative_macro);
    } catch (const std::invalid_argument&) {
        rejected = true;
    }
    require(rejected,
            "stable registration accepted a still-negative zero-hop macro");
}

void test_deep_tree_maintenance_is_stack_safe() {
    constexpr std::size_t depth = 50000;
    albf::TheoremGraph graph;
    graph.reserve_vertices(depth + 2);
    graph.reserve_edges(depth + 1);

    std::vector<albf::TheoremVertexId> vertices;
    std::vector<albf::TheoremEdgeId> edges;
    vertices.reserve(depth + 1);
    edges.reserve(depth);
    for (std::size_t index = 0; index <= depth; ++index) {
        vertices.push_back(graph.add_original_vertex());
    }
    const auto steiner = graph.add_steiner_vertex(1);
    for (std::size_t index = 0; index < depth; ++index) {
        edges.push_back(
            graph.add_edge(vertices[index], vertices[index + 1], 0.0));
    }

    albf::MaintainInvariant invariant(graph, false);
    albf::InvariantTreeSpec tree;
    tree.direction = albf::InvariantTreeDirection::Out;
    tree.level = 1;
    tree.root = vertices.front();
    tree.steiner = steiner;
    tree.delta = -1.0;
    tree.tree_edges = edges;
    const auto tree_id = invariant.insert_tree(std::move(tree));

    const auto unchanged = invariant.maintain();
    require(unchanged.repaired_occurrences == 0 &&
                unchanged.pruned_tree_nodes == 0 &&
                invariant.contains_vertex(tree_id, vertices.back()),
            "deep valid tree changed during no-op maintenance");
    invariant.validate_or_throw();

    // Raising Delta to zero makes the first non-root internal node the prune
    // frontier.  This exercises iterative preorder descendant collection and
    // postorder retirement across the entire remaining deep suffix.
    std::vector<double> potential(graph.vertex_count(), 0.0);
    potential[steiner] = 1.0;
    const auto pruned = invariant.reweight_and_maintain(potential);
    require(pruned.created_boundary_edges == 1 &&
                pruned.pruned_tree_nodes == depth - 1 &&
                invariant.contains_vertex(tree_id, vertices[1]) &&
                !invariant.contains_vertex(tree_id, vertices.back()),
            "deep tree suffix was not pruned iteratively");
    invariant.validate_or_throw();
}

}  // namespace

int main() {
    try {
        test_macro_prune_and_higher_tree_propagation();
        test_in_tree_prunes_in_forward_edge_order();
        test_invalid_potential_is_rejected_before_mutation();
        test_long_replacement_chain_uses_bounded_resolution_storage();
        test_many_logical_roots_share_one_replacement_suffix();
        test_stable_macro_batch_counts_shared_dag_once();
        test_deep_tree_maintenance_is_stack_safe();
    } catch (const std::exception& error) {
        std::cerr << "invariant_test failed: " << error.what() << '\n';
        return 1;
    }
    std::cout << "invariant_test passed\n";
    return 0;
}
