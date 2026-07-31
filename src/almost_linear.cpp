#include "albf/almost_linear.hpp"

#include <algorithm>
#include <array>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <iterator>
#include <limits>
#include <map>
#include <optional>
#include <queue>
#include <random>
#include <set>
#include <stdexcept>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

namespace albf {
namespace {

#ifdef ALBF_TESTING
std::uint64_t *preserved_boundary_probe = nullptr;
#endif

// The Section 4.4 charging weights are nonnegative and need only addition,
// multiplication, and comparison. Keeping them arbitrary precision makes the
// smaller-side decisions exact without changing the public graph-weight type.
class AnalysisWeight {
public:
  AnalysisWeight() = default;

  AnalysisWeight(std::uint64_t value) {
    while (value != 0) {
      limbs_.push_back(static_cast<std::uint32_t>(value));
      value >>= 32U;
    }
  }

  AnalysisWeight &operator+=(const AnalysisWeight &other) {
    const std::size_t size = std::max(limbs_.size(), other.limbs_.size());
    limbs_.resize(size, 0);
    std::uint64_t carry = 0;
    for (std::size_t index = 0; index < size; ++index) {
      const std::uint64_t right =
          index < other.limbs_.size() ? other.limbs_[index] : 0;
      const std::uint64_t sum =
          static_cast<std::uint64_t>(limbs_[index]) + right + carry;
      limbs_[index] = static_cast<std::uint32_t>(sum);
      carry = sum >> 32U;
    }
    if (carry != 0) {
      limbs_.push_back(static_cast<std::uint32_t>(carry));
    }
    return *this;
  }

  AnalysisWeight &operator*=(const AnalysisWeight &other) {
    if (limbs_.empty() || other.limbs_.empty()) {
      limbs_.clear();
      return *this;
    }
    std::vector<std::uint32_t> product(limbs_.size() + other.limbs_.size(), 0);
    for (std::size_t left = 0; left < limbs_.size(); ++left) {
      std::uint64_t carry = 0;
      for (std::size_t right = 0; right < other.limbs_.size(); ++right) {
        const std::size_t position = left + right;
        const std::uint64_t value =
            static_cast<std::uint64_t>(limbs_[left]) * other.limbs_[right] +
            product[position] + carry;
        product[position] = static_cast<std::uint32_t>(value);
        carry = value >> 32U;
      }
      std::size_t position = left + other.limbs_.size();
      while (carry != 0) {
        if (position == product.size()) {
          product.push_back(0);
        }
        const std::uint64_t value =
            static_cast<std::uint64_t>(product[position]) + carry;
        product[position] = static_cast<std::uint32_t>(value);
        carry = value >> 32U;
        ++position;
      }
    }
    while (!product.empty() && product.back() == 0) {
      product.pop_back();
    }
    limbs_ = std::move(product);
    return *this;
  }

  friend AnalysisWeight operator+(AnalysisWeight left,
                                  const AnalysisWeight &right) {
    left += right;
    return left;
  }

  friend AnalysisWeight operator*(AnalysisWeight left,
                                  const AnalysisWeight &right) {
    left *= right;
    return left;
  }

  friend bool operator<=(const AnalysisWeight &left,
                         const AnalysisWeight &right) noexcept {
    if (left.limbs_.size() != right.limbs_.size()) {
      return left.limbs_.size() < right.limbs_.size();
    }
    for (std::size_t index = left.limbs_.size(); index-- > 0;) {
      if (left.limbs_[index] != right.limbs_[index]) {
        return left.limbs_[index] < right.limbs_[index];
      }
    }
    return true;
  }

  // Writes left + right into an existing value, reusing its limb capacity.
  // The paired search compares two such sums on every frontier step, so the
  // allocating operator+ would otherwise dominate that loop.
  static void add_into(const AnalysisWeight &left, const AnalysisWeight &right,
                       AnalysisWeight &out) {
    const std::size_t size = std::max(left.limbs_.size(), right.limbs_.size());
    out.limbs_.assign(size, 0);
    std::uint64_t carry = 0;
    for (std::size_t index = 0; index < size; ++index) {
      const std::uint64_t sum =
          (index < left.limbs_.size()
               ? static_cast<std::uint64_t>(left.limbs_[index])
               : 0) +
          (index < right.limbs_.size()
               ? static_cast<std::uint64_t>(right.limbs_[index])
               : 0) +
          carry;
      out.limbs_[index] = static_cast<std::uint32_t>(sum);
      carry = sum >> 32U;
    }
    if (carry != 0) {
      out.limbs_.push_back(static_cast<std::uint32_t>(carry));
    }
  }

private:
  std::vector<std::uint32_t> limbs_;
};

// Footnote 5 isolates equal-weight paths by adding a random nonnegative
// infinitesimal to every primitive edge and comparing path sums
// lexicographically after the integer weight. Tags live on millions of graph
// and maintenance-tree records, so keep them inline rather than reusing the
// heap-backed analysis integer above. Three random limbs give 192 isolation
// bits; the fourth covers the sum of any materialized simple path (at most
// size_t-max arcs). Persistent replacement arithmetic is checked as well.
class IsolationTag {
public:
  IsolationTag() = default;

  [[nodiscard]] static IsolationTag
  random_nonzero(std::mt19937_64 &random) {
    IsolationTag result;
    do {
      result.limbs_[0] = random();
      result.limbs_[1] = random();
      result.limbs_[2] = random();
    } while (result.limbs_[0] == 0 && result.limbs_[1] == 0 &&
             result.limbs_[2] == 0);
    return result;
  }

  IsolationTag &operator+=(const IsolationTag &other) {
    std::uint64_t carry = 0;
    for (std::size_t index = 0; index < limbs_.size(); ++index) {
      const std::uint64_t first = limbs_[index] + other.limbs_[index];
      const bool first_carry = first < limbs_[index];
      const std::uint64_t sum = first + carry;
      const bool second_carry = sum < first;
      limbs_[index] = sum;
      carry = static_cast<std::uint64_t>(first_carry || second_carry);
    }
    if (carry != 0) {
      throw std::overflow_error("isolation-tag addition overflow");
    }
    return *this;
  }

  IsolationTag &operator-=(const IsolationTag &other) {
    if (*this < other) {
      throw std::logic_error("isolation-tag subtraction underflow");
    }
    std::uint64_t borrow = 0;
    for (std::size_t index = 0; index < limbs_.size(); ++index) {
      const std::uint64_t subtrahend = other.limbs_[index] + borrow;
      const bool subtrahend_overflow = subtrahend < other.limbs_[index];
      const bool next_borrow =
          subtrahend_overflow || limbs_[index] < subtrahend;
      limbs_[index] -= subtrahend;
      borrow = static_cast<std::uint64_t>(next_borrow);
    }
    if (borrow != 0) {
      throw std::logic_error("isolation-tag subtraction underflow");
    }
    return *this;
  }

  friend IsolationTag operator+(IsolationTag left,
                                const IsolationTag &right) {
    left += right;
    return left;
  }

  friend IsolationTag operator-(IsolationTag left,
                                const IsolationTag &right) {
    left -= right;
    return left;
  }

  friend bool operator==(const IsolationTag &left,
                         const IsolationTag &right) noexcept {
    return left.limbs_ == right.limbs_;
  }

  friend bool operator!=(const IsolationTag &left,
                         const IsolationTag &right) noexcept {
    return !(left == right);
  }

  friend bool operator<(const IsolationTag &left,
                        const IsolationTag &right) noexcept {
    for (std::size_t index = left.limbs_.size(); index-- > 0;) {
      if (left.limbs_[index] != right.limbs_[index]) {
        return left.limbs_[index] < right.limbs_[index];
      }
    }
    return false;
  }

private:
  std::array<std::uint64_t, 4> limbs_{};
};

class IsolationTagGenerator {
public:
  explicit IsolationTagGenerator(std::mt19937_64 &random) : random_(random) {}

  [[nodiscard]] IsolationTag next() {
    return IsolationTag::random_nonzero(random_);
  }

private:
  std::mt19937_64 &random_;
};

class IsolationCollision : public std::runtime_error {
public:
  IsolationCollision()
      : std::runtime_error(
            "two distinct canonical paths received one isolation label") {}
};

enum class EdgeRole : std::uint8_t {
  real,
  auxiliary,
};

enum class EdgeView : std::uint8_t {
  real_only,
  all,
};

using OwnerId = std::size_t;
constexpr OwnerId kNoOwner = std::numeric_limits<OwnerId>::max();
constexpr EdgeId kNoEdge = std::numeric_limits<EdgeId>::max();
constexpr std::size_t kNoTreeNode = std::numeric_limits<std::size_t>::max();

// The last physical arc supplies a stable representation key and lets the
// searches recognize the failed isolation event (equal weight and tag but
// distinct parents). Sorting endpoints makes the key invariant under the
// reversed searches used to build incoming trees.
struct CanonicalArcKey {
  IsolationTag tag;
  Vertex endpoint_low = 0;
  Vertex endpoint_high = 0;
  EdgeRole role = EdgeRole::real;
  OwnerId owner = kNoOwner;

  [[nodiscard]] bool operator==(const CanonicalArcKey &other) const noexcept {
    return tag == other.tag && endpoint_low == other.endpoint_low &&
           endpoint_high == other.endpoint_high && role == other.role &&
           owner == other.owner;
  }

  [[nodiscard]] bool operator!=(const CanonicalArcKey &other) const noexcept {
    return !(*this == other);
  }
};

[[nodiscard]] CanonicalArcKey
canonical_arc_key(Vertex from, Vertex to, const IsolationTag &tag,
                  EdgeRole role, OwnerId owner) {
  return CanonicalArcKey{tag, std::min(from, to), std::max(from, to), role,
                         owner};
}

struct WorkEdge {
  Vertex from = 0;
  Vertex to = 0;
  Weight weight = 0;
  IsolationTag tag;
  EdgeRole role = EdgeRole::real;
  bool negative_hop = false;
  OwnerId managed_owner = kNoOwner;
  // Search history is charged only from the time this directed core
  // adjacency exists. Pending S4/S5 edges are therefore born at insertion.
  // If normalization refines an adjacency already used by an older owner,
  // however, its first/last directional certificates move to the
  // corresponding first/last split arcs.
  std::uint64_t forward_history_birth = 0;
  std::uint64_t backward_history_birth = 0;
};

struct CoreHistoryBirth {
  std::uint64_t forward = 0;
  std::uint64_t backward = 0;
};

struct MaintainedTreeNode {
  Vertex vertex = 0;
  Weight distance = 0;
  std::size_t parent = kNoTreeNode;
  bool boundary = false;
  OwnerId parent_managed_owner = kNoOwner;
  EdgeRole parent_role = EdgeRole::real;
  IsolationTag tag;
};

struct MaintainedTree {
  // Nodes are parent-before-child. Boundary nodes are exactly the leaves with
  // a live shortcut incident to the owner's Steiner vertex.
  std::vector<MaintainedTreeNode> nodes;
  // The outgoing root-to-negative-target path is protected from threshold
  // pruning. Normalization may expand its negative arc into a longer physical
  // path, so this prefix is dynamic. The incoming tree has prefix length one.
  std::size_t protected_prefix = 0;
};

struct MaintainedOwner {
  std::size_t level = 0;
  Vertex root = 0;
  Vertex negative_target = 0;
  Vertex steiner = 0;
  Weight anchor_weight = 0;
  Weight delta = 0;
  MaintainedTree incoming;
  MaintainedTree outgoing;
  // Every managed boundary represents a lower-graph path plus one virtual
  // owner arc.  The fresh offset isolates that macro representation from the
  // unfolded path, while using the same offset at every boundary makes
  // cut-and-suffix replacements preserve their aggregate tag exactly.
  IsolationTag incoming_tag_offset;
  IsolationTag outgoing_tag_offset;
};

[[nodiscard]] bool visible(const WorkEdge &edge, EdgeView view) {
  return view == EdgeView::all || edge.role == EdgeRole::real;
}

// One vertex's slice of a flat adjacency array.
// WorkGraph contains only the state used by the paper: adjacency, Steiner
// levels, historical search counters, and the insertion-time in/out trees
// maintained by Section 4.6. Reweighting prunes those trees and splices an
// equal-weight replacement; Section 4.5's unfolding argument charges their
// boundaries to the fixed E_0 of this recursion node.
//
// Adjacency is a flat compressed-row index rebuilt on demand. Every caller
// either mutates or searches, never both at once: a layered instance appends
// its whole edge set before anything reads it, and a shortcut round installs
// its new edges only after the last paired search. So a graph is indexed O(1)
// times per round at O(n+m) each -- the same total as appending into n
// separate vectors, without n allocations or their per-vertex headers. This
// reduces constants; it does not make an explicit multi-layer copy of a
// billion-vertex graph practically representable.
class WorkGraph {
public:
  explicit WorkGraph(std::size_t vertices = 0)
      : level_(vertices, 0), count_forward_(vertices, 0),
        count_backward_(vertices, 0) {}

  [[nodiscard]] std::size_t vertex_count() const noexcept {
    return level_.size();
  }

  [[nodiscard]] std::size_t edge_count() const noexcept {
    return edges_.size();
  }

  [[nodiscard]] std::size_t owner_count() const noexcept {
    return owners_.size();
  }

  void reserve_vertices(std::size_t capacity) {
    level_.reserve(capacity);
    count_forward_.reserve(capacity);
    count_backward_.reserve(capacity);
  }

  void reserve_edges(std::size_t capacity) { edges_.reserve(capacity); }

  void reserve_owners(std::size_t capacity) { owners_.reserve(capacity); }

  [[nodiscard]] std::size_t maintenance_node_count() const {
    std::size_t count = 0;
    for (const MaintainedOwner &owner : owners_) {
      if (owner.incoming.nodes.size() >
          std::numeric_limits<std::size_t>::max() -
              owner.outgoing.nodes.size()) {
        throw std::overflow_error("maintenance tree-node count overflow");
      }
      const std::size_t owner_nodes =
          owner.incoming.nodes.size() + owner.outgoing.nodes.size();
      if (owner_nodes > std::numeric_limits<std::size_t>::max() - count) {
        throw std::overflow_error("maintenance tree-node count overflow");
      }
      count += owner_nodes;
    }
    return count;
  }

  Vertex add_vertex(std::size_t level = 0, std::uint64_t count_forward = 0,
                    std::uint64_t count_backward = 0) {
    const Vertex vertex = level_.size();
    level_.push_back(level);
    count_forward_.push_back(count_forward);
    count_backward_.push_back(count_backward);
    indexed_ = false;
    return vertex;
  }

  EdgeId add_edge(Vertex from, Vertex to, Weight weight,
                  EdgeRole role = EdgeRole::real,
                  OwnerId managed_owner = kNoOwner,
                  IsolationTag tag = {},
                  std::optional<CoreHistoryBirth> history_birth =
                      std::nullopt) {
    validate_vertex(from);
    validate_vertex(to);
    if (managed_owner != kNoOwner && managed_owner >= owners_.size()) {
      throw std::out_of_range("managed edge owner is outside the graph");
    }
    const CoreHistoryBirth birth =
        history_birth.value_or(
            CoreHistoryBirth{count_forward_[from], count_backward_[to]});
    if (birth.forward > count_forward_[from] ||
        birth.backward > count_backward_[to]) {
      throw std::logic_error(
          "core-adjacency history predates its endpoint counters");
    }
    const EdgeId id = edges_.size();
    edges_.push_back(WorkEdge{
        from, to, weight, tag, role, false, managed_owner,
        birth.forward, birth.backward});
    indexed_ = false;
    return id;
  }

  OwnerId add_owner(MaintainedOwner owner) {
    validate_vertex(owner.root);
    validate_vertex(owner.negative_target);
    validate_vertex(owner.steiner);
    if (owner.level == 0 || level(owner.steiner) != owner.level ||
        level(owner.root) >= owner.level ||
        level(owner.negative_target) >= owner.level) {
      throw std::logic_error("invalid maintained shortcut owner");
    }
    const auto validate_tree = [&](const MaintainedTree &tree,
                                   std::size_t minimum_protected_prefix) {
      if (tree.protected_prefix < minimum_protected_prefix ||
          tree.nodes.size() < tree.protected_prefix) {
        throw std::logic_error("maintained tree is missing its root prefix");
      }
      for (std::size_t index = 0; index < tree.nodes.size(); ++index) {
        const MaintainedTreeNode &node = tree.nodes[index];
        validate_vertex(node.vertex);
        if (level(node.vertex) >= owner.level) {
          throw std::logic_error(
              "maintained tree escaped the owner's lower levels");
        }
        if (index == 0) {
          if (node.parent != kNoTreeNode ||
              node.parent_managed_owner != kNoOwner) {
            throw std::logic_error("maintained tree root has a parent");
          }
        } else if (node.parent >= index) {
          throw std::logic_error(
              "maintained tree is not in parent-before-child order");
        }
        if (node.parent_managed_owner != kNoOwner &&
            node.parent_managed_owner >= owners_.size()) {
          throw std::logic_error(
              "maintained tree references a non-lower owner");
        }
        if (node.parent_managed_owner != kNoOwner &&
            owners_[node.parent_managed_owner].level >= owner.level) {
          throw std::logic_error(
              "maintained tree references a non-lower owner level");
        }
        if (index < tree.protected_prefix && node.boundary) {
          throw std::logic_error(
              "maintained tree root prefix cannot be a boundary");
        }
        if (index != 0 && index < tree.protected_prefix &&
            (node.parent + 1 != index ||
             node.parent_managed_owner != kNoOwner)) {
          throw std::logic_error(
              "maintained tree protected prefix is not a physical path");
        }
      }
    };
    validate_tree(owner.incoming, 1);
    validate_tree(owner.outgoing, 2);
    if (owner.incoming.nodes.front().vertex != owner.root ||
        owner.outgoing.nodes.front().vertex != owner.root ||
        owner.outgoing.nodes[owner.outgoing.protected_prefix - 1].vertex !=
            owner.negative_target) {
      throw std::logic_error("maintained tree roots do not match the owner");
    }
    const OwnerId id = owners_.size();
    owners_.push_back(std::move(owner));
    return id;
  }

  [[nodiscard]] const MaintainedOwner &owner(OwnerId id) const {
    if (id >= owners_.size()) {
      throw std::out_of_range("maintained owner is outside the graph");
    }
    return owners_[id];
  }

  [[nodiscard]] MaintainedOwner &owner(OwnerId id) {
    if (id >= owners_.size()) {
      throw std::out_of_range("maintained owner is outside the graph");
    }
    return owners_[id];
  }

  [[nodiscard]] const std::vector<MaintainedOwner> &owners() const noexcept {
    return owners_;
  }

  [[nodiscard]] std::vector<MaintainedOwner> &owners() noexcept {
    return owners_;
  }

  [[nodiscard]] const WorkEdge &edge(EdgeId id) const {
    if (id >= edges_.size()) {
      throw std::out_of_range("work edge is outside the graph");
    }
    return edges_[id];
  }

  [[nodiscard]] WorkEdge &edge(EdgeId id) {
    if (id >= edges_.size()) {
      throw std::out_of_range("work edge is outside the graph");
    }
    return edges_[id];
  }

  [[nodiscard]] const std::vector<WorkEdge> &edges() const noexcept {
    return edges_;
  }

  [[nodiscard]] std::vector<WorkEdge> &edges() noexcept { return edges_; }

  [[nodiscard]] EdgeIdRange outgoing_edges(Vertex vertex) const {
    validate_vertex(vertex);
    index_adjacency();
    return slice(outgoing_, outgoing_begin_, vertex);
  }

  [[nodiscard]] EdgeIdRange incoming_edges(Vertex vertex) const {
    validate_vertex(vertex);
    index_adjacency();
    return slice(incoming_, incoming_begin_, vertex);
  }

  [[nodiscard]] std::size_t level(Vertex vertex) const {
    validate_vertex(vertex);
    return level_[vertex];
  }

  [[nodiscard]] std::uint64_t count_forward(Vertex vertex) const {
    validate_vertex(vertex);
    return count_forward_[vertex];
  }

  [[nodiscard]] std::uint64_t count_backward(Vertex vertex) const {
    validate_vertex(vertex);
    return count_backward_[vertex];
  }

  [[nodiscard]] std::size_t maximum_level() const noexcept {
    if (level_.empty()) {
      return 0;
    }
    return *std::max_element(level_.begin(), level_.end());
  }

  void increment_forward(Vertex vertex, std::uint64_t amount = 1) {
    validate_vertex(vertex);
    if (std::numeric_limits<std::uint64_t>::max() - count_forward_[vertex] <
        amount) {
      throw std::overflow_error("forward-search counter overflow");
    }
    count_forward_[vertex] += amount;
  }

  void increment_backward(Vertex vertex, std::uint64_t amount = 1) {
    validate_vertex(vertex);
    if (std::numeric_limits<std::uint64_t>::max() - count_backward_[vertex] <
        amount) {
      throw std::overflow_error("backward-search counter overflow");
    }
    count_backward_[vertex] += amount;
  }

  void freeze_negative_hops() {
    for (WorkEdge &edge : edges_) {
      edge.negative_hop = edge.weight < 0;
    }
  }

  void remove_managed_boundaries() {
    edges_.erase(
        std::remove_if(edges_.begin(), edges_.end(),
                       [](const WorkEdge &edge) {
                         return edge.managed_owner != kNoOwner;
                       }),
        edges_.end());
    indexed_ = false;
  }

private:
  void validate_vertex(Vertex vertex) const {
    if (vertex >= vertex_count()) {
      throw std::out_of_range("work vertex is outside the graph");
    }
  }

  [[nodiscard]] static EdgeIdRange
  slice(const std::vector<EdgeId> &values,
        const std::vector<std::size_t> &offsets, Vertex vertex) noexcept {
    const std::size_t begin = offsets[vertex];
    const std::size_t size = offsets[vertex + 1] - begin;
    return size == 0 ? EdgeIdRange{}
                     : EdgeIdRange(values.data() + begin, size);
  }

  // Counting sort of the edge list by tail and by head. Edges within one
  // vertex keep their insertion order, which the searches rely on for
  // reproducibility.
  void index_adjacency() const {
    if (indexed_) {
      return;
    }
    const std::size_t n = vertex_count();
    outgoing_begin_.assign(n + 1, 0);
    incoming_begin_.assign(n + 1, 0);
    for (const WorkEdge &edge : edges_) {
      ++outgoing_begin_[edge.from];
      ++incoming_begin_[edge.to];
    }
    // Exclusive prefix sum: entry v becomes the start of v's slice.
    std::size_t outgoing_total = 0;
    std::size_t incoming_total = 0;
    for (Vertex vertex = 0; vertex <= n; ++vertex) {
      const std::size_t outgoing_degree = outgoing_begin_[vertex];
      const std::size_t incoming_degree = incoming_begin_[vertex];
      outgoing_begin_[vertex] = outgoing_total;
      incoming_begin_[vertex] = incoming_total;
      outgoing_total += outgoing_degree;
      incoming_total += incoming_degree;
    }
    outgoing_.resize(edges_.size());
    incoming_.resize(edges_.size());
    // Placing an edge advances its vertex's start, so once every edge is
    // placed each entry holds the end of its slice, which is the start of the
    // next one. Shifting the array up by one restores the starts, which avoids
    // a second cursor array the size of the vertex set.
    for (EdgeId id = 0; id < edges_.size(); ++id) {
      outgoing_[outgoing_begin_[edges_[id].from]++] = id;
      incoming_[incoming_begin_[edges_[id].to]++] = id;
    }
    for (Vertex vertex = n; vertex > 0; --vertex) {
      outgoing_begin_[vertex] = outgoing_begin_[vertex - 1];
      incoming_begin_[vertex] = incoming_begin_[vertex - 1];
    }
    outgoing_begin_.front() = 0;
    incoming_begin_.front() = 0;
    indexed_ = true;
  }

  std::vector<WorkEdge> edges_;
  std::vector<std::size_t> level_;
  std::vector<std::uint64_t> count_forward_;
  std::vector<std::uint64_t> count_backward_;
  std::vector<MaintainedOwner> owners_;
  mutable std::vector<EdgeId> outgoing_;
  mutable std::vector<EdgeId> incoming_;
  mutable std::vector<std::size_t> outgoing_begin_{0};
  mutable std::vector<std::size_t> incoming_begin_{0};
  mutable bool indexed_ = true;
};

struct Seed {
  Vertex vertex = 0;
  Weight distance = 0;
};

struct Labels {
  std::vector<Weight> distance;
  std::vector<bool> finite;
};

struct Parameters {
  std::size_t b = 2;
  std::size_t h = 1;
  std::size_t base = 2;
};

// G_0 for one recursion-tree node.  It is captured once, after that node's
// input normalization, and is never replaced by the growing current graph.
// Total edge volume pays for scans.  The lambda baseline uses only the
// level-zero core: inherited shortcut/tree state is accounted separately and
// must not become the origin of another b^O(1) shortcut charge.  This is the
// executable state used by the conditional accounting; as documented in
// docs/complexity-audit.md, the v1 Lambda argument does not prove that the
// resulting per-round losses are noncompounding.
struct OriginalMeasure {
  std::size_t total_edges = 0;
  std::size_t core_edges = 0;
};

[[nodiscard]] std::size_t core_edge_count(const WorkGraph &graph) {
  return static_cast<std::size_t>(std::count_if(
      graph.edges().begin(), graph.edges().end(), [&](const WorkEdge &edge) {
        return graph.level(edge.from) == 0 && graph.level(edge.to) == 0;
      }));
}

[[nodiscard]] Parameters parameters_for(std::size_t vertex_count,
                                        const AlmostLinearOptions &options,
                                        AlmostLinearStats &stats) {
  const long double n =
      static_cast<long double>(std::max<std::size_t>(vertex_count, 2));
  const long double log_n = std::max<long double>(1.0L, std::log2(n));

  Parameters result;
  const long double raw_b = std::exp2(std::sqrt(log_n));
  if (raw_b >
      static_cast<long double>(std::numeric_limits<std::size_t>::max())) {
    throw std::overflow_error("paper branching factor does not fit size_t");
  }
  result.b = options.branching_factor != 0
                 ? options.branching_factor
                 : static_cast<std::size_t>(std::ceil(raw_b));

  if (options.hop_bound != 0) {
    result.h = options.hop_bound;
  } else {
    // The paper takes h = Theta(log^10 n).  A literal log^10 n is
    // astronomically large at ordinary machine sizes, so explicit layering
    // degenerates to h=|E_hop| after the cycle-free materialization clamp
    // below. Use one generalized asymptotic schedule instead:
    //
    //   h = 2^(2*(log_2 n)^(1/4)).
    //
    // It eventually dominates log^C n for every fixed C (and therefore the
    // paper's unfolding requirement), while multiplying O(h)-size layered
    // instances through O(sqrt(log n)) recursion levels costs only
    // 2^O(log^(3/4) n) = n^o(1).  This is a single
    // graph-family-independent size schedule, not a finite-size fallback.
    const long double fourth_root_log =
        std::sqrt(std::sqrt(log_n));
    const long double raw_h = std::exp2(2.0L * fourth_root_log);
    if (raw_h >
        static_cast<long double>(std::numeric_limits<std::size_t>::max())) {
      throw std::overflow_error("asymptotic hop bound does not fit size_t");
    }
    result.h = static_cast<std::size_t>(std::ceil(raw_h));
  }
  if (options.base_negative_vertices != 0) {
    result.base = options.base_negative_vertices;
  } else {
    if (result.b > std::numeric_limits<std::size_t>::max() / result.b) {
      throw std::overflow_error("base negative-vertex bound overflow");
    }
    const std::size_t square = result.b * result.b;
    if (square > std::numeric_limits<std::size_t>::max() / result.b) {
      throw std::overflow_error("base negative-vertex bound overflow");
    }
    result.base = square * result.b;
  }

  if (result.b < 2 || result.h == 0 || result.base == 0) {
    throw std::invalid_argument(
        "branching factor must be >=2 and h/base must be positive");
  }
  // fixing_potential adds one before converting the hop bound to Weight.
  if (static_cast<std::uintmax_t>(result.h) >=
          static_cast<std::uintmax_t>(
              std::numeric_limits<Weight>::max()) ||
      result.h > std::numeric_limits<std::size_t>::max() - 2) {
    throw std::overflow_error(
        "hop bound is too large for layered weight/index arithmetic");
  }
  if (options.branching_factor != 0 || options.hop_bound != 0 ||
      options.base_negative_vertices != 0) {
    stats.asymptotic_parameters = false;
  }
  stats.branching_factor = result.b;
  stats.hop_bound = result.h;
  stats.base_negative_vertices = result.base;
  return result;
}

struct PhysicalTreeArc {
  Vertex from = 0;
  Vertex to = 0;
  Weight weight = 0;
  OwnerId managed_owner = kNoOwner;
  EdgeRole role = EdgeRole::real;
  IsolationTag tag;
};

[[nodiscard]] PhysicalTreeArc
physical_tree_arc(const MaintainedTree &tree, std::size_t child,
                  bool outgoing) {
  if (child == 0 || child >= tree.nodes.size()) {
    throw std::logic_error("invalid maintained-tree child");
  }
  const MaintainedTreeNode &node = tree.nodes[child];
  if (node.parent >= child) {
    throw std::logic_error("maintained tree lost parent order");
  }
  const MaintainedTreeNode &parent = tree.nodes[node.parent];
  const Weight weight = checked_weight_sub(node.distance, parent.distance);
  const IsolationTag tag = node.tag - parent.tag;
  return outgoing ? PhysicalTreeArc{parent.vertex, node.vertex, weight,
                                    node.parent_managed_owner,
                                    node.parent_role, tag}
                  : PhysicalTreeArc{node.vertex, parent.vertex, weight,
                                    node.parent_managed_owner,
                                    node.parent_role, tag};
}

struct NegativeNormalizationGroup {
  EdgeRole role = EdgeRole::real;
  Vertex tail = 0;
  Weight minimum = 0;
  std::uint64_t minimum_forward_history_birth = 0;
  Vertex entry = 0;
  Vertex exit = 0;
  std::size_t begin = 0;
  std::size_t end = 0;
};

// Lemma 1.2, applied only where I1 is not already true. Every nonnegative
// occurrence is retained: parallel nonnegative edges consume no negative hop
// and cannot be discarded merely because a negative parallel edge is shorter.
//
// A group is keyed by (role, tail), which identifies it as precisely as the
// full edge signature would: an edge is compliant only when its tail carries a
// single negative incidence, so the negative out-edges of one (role, tail)
// are either that one compliant edge or all non-compliant together.
// Consume the graph so the already-normalized case returns its storage
// directly; recursive fixing copies satisfy I1 by construction.
[[nodiscard]] WorkGraph normalize(WorkGraph input) {
  using GroupKey = std::pair<EdgeRole, Vertex>;
  const std::size_t n = input.vertex_count();
  const std::size_t old_edge_count = input.edge_count();
  // Only equality with one matters below, so cap degree/incidence counts at
  // two instead of allocating three size_t arrays per vertex.
  std::vector<std::uint8_t> outgoing_count(n, 0);
  std::vector<std::uint8_t> incoming_count(n, 0);
  std::vector<std::uint8_t> negative_incidence(n, 0);
  const auto increment = [](std::uint8_t &value) {
    value += static_cast<std::uint8_t>(value < 2);
  };
  for (const WorkEdge &edge : input.edges()) {
    increment(outgoing_count[edge.from]);
    increment(incoming_count[edge.to]);
    if (edge.weight >= 0) {
      continue;
    }
    if (edge.managed_owner != kNoOwner) {
      throw std::logic_error("a managed boundary edge became negative");
    }
    increment(negative_incidence[edge.from]);
    if (edge.to != edge.from) {
      increment(negative_incidence[edge.to]);
    }
  }

  std::vector<std::pair<GroupKey, EdgeId>> to_group;
  for (EdgeId id = 0; id < old_edge_count; ++id) {
    const WorkEdge &edge = input.edge(id);
    if (edge.weight >= 0) {
      continue;
    }
    const bool compliant =
        negative_incidence[edge.from] == 1 &&
        negative_incidence[edge.to] == 1 &&
        (edge.role == EdgeRole::auxiliary ||
         (outgoing_count[edge.from] == 1 && incoming_count[edge.to] == 1));
    if (!compliant) {
      to_group.emplace_back(GroupKey{edge.role, edge.from}, id);
    }
  }
  std::stable_sort(to_group.begin(), to_group.end(),
                   [](const auto &left, const auto &right) {
                     return left.first < right.first;
                   });
  if (to_group.empty()) {
    return input;
  }

  std::size_t group_count = 0;
  for (std::size_t index = 0; index < to_group.size(); ++index) {
    if (index == 0 || to_group[index].first != to_group[index - 1].first) {
      ++group_count;
    }
  }
  if (group_count >
      (std::numeric_limits<std::size_t>::max() -
       std::max(n, old_edge_count)) /
          2) {
    throw std::overflow_error("normalized graph size overflow");
  }
  const std::size_t overhead = 2 * group_count;
  input.reserve_vertices(n + overhead);
  input.reserve_edges(old_edge_count + overhead);

  // Groups stay in sorted GroupKey order, so the tree rewrite below can find a
  // group by binary search instead of keeping a signature-keyed map.
  std::vector<NegativeNormalizationGroup> groups;
  groups.reserve(group_count);
  for (std::size_t begin = 0; begin < to_group.size();) {
    std::size_t end = begin;
    const WorkEdge &first = input.edge(to_group[begin].second);
    Weight minimum = first.weight;
    std::uint64_t minimum_forward_history_birth =
        first.forward_history_birth;
    while (end < to_group.size() &&
           to_group[end].first == to_group[begin].first) {
      const WorkEdge &edge = input.edge(to_group[end].second);
      minimum = std::min(minimum, edge.weight);
      minimum_forward_history_birth =
          std::min(minimum_forward_history_birth,
                   edge.forward_history_birth);
      ++end;
    }
    const Vertex entry = input.add_vertex();
    const Vertex exit = input.add_vertex();
    groups.push_back(NegativeNormalizationGroup{
        to_group[begin].first.first, to_group[begin].first.second, minimum,
        minimum_forward_history_birth, entry, exit, begin, end});
    begin = end;
  }

  const auto find_group = [&](EdgeRole role, Vertex tail) -> std::size_t {
    const auto found = std::lower_bound(
        groups.begin(), groups.end(), GroupKey{role, tail},
        [](const NegativeNormalizationGroup &group, const GroupKey &key) {
          return GroupKey{group.role, group.tail} < key;
        });
    if (found == groups.end() || found->role != role || found->tail != tail) {
      return kNoTreeNode;
    }
    return static_cast<std::size_t>(found - groups.begin());
  };

  // A tree's negative arc is its protected center edge. If normalization split
  // that edge into tail->entry->exit->head, the tree has to follow the split.
  const auto normalized_tree = [&](const MaintainedTree &tree, bool outgoing) {
    if (tree.protected_prefix == 0 ||
        tree.protected_prefix > tree.nodes.size()) {
      throw std::logic_error("invalid maintained-tree protected prefix");
    }
    MaintainedTree mapped;
    mapped.nodes.reserve(tree.nodes.size() + 2);
    mapped.protected_prefix = tree.protected_prefix;
    std::vector<std::size_t> remap(tree.nodes.size(), kNoTreeNode);
    mapped.nodes.push_back(tree.nodes.front());
    remap.front() = 0;
    for (std::size_t index = 1; index < tree.nodes.size(); ++index) {
      const MaintainedTreeNode &old = tree.nodes[index];
      if (old.parent >= index || remap[old.parent] == kNoTreeNode) {
        throw std::logic_error("maintained tree is not parent-before-child");
      }
      const PhysicalTreeArc physical = physical_tree_arc(tree, index, outgoing);
      if (physical.weight < 0 && index >= tree.protected_prefix) {
        throw std::logic_error(
            "negative maintained-tree edge escaped the protected prefix");
      }

      MaintainedTreeNode node = old;
      node.parent = remap[old.parent];
      const std::size_t group_index =
          physical.weight < 0 ? find_group(physical.role, physical.from)
                              : kNoTreeNode;
      if (group_index != kNoTreeNode) {
        if (!outgoing) {
          throw std::logic_error(
              "incoming tree acquired a negative protected edge");
        }
        const NegativeNormalizationGroup &group = groups[group_index];
        const MaintainedTreeNode &parent = mapped.nodes[node.parent];
        const std::size_t entry_index = mapped.nodes.size();
        mapped.nodes.push_back(MaintainedTreeNode{group.entry, parent.distance,
                                                  node.parent, false, kNoOwner,
                                                  group.role, parent.tag});
        const std::size_t exit_index = mapped.nodes.size();
        mapped.nodes.push_back(MaintainedTreeNode{
            group.exit, checked_weight_add(parent.distance, group.minimum),
            entry_index, false, kNoOwner, group.role, parent.tag});
        node.parent = exit_index;
        node.parent_managed_owner = kNoOwner;
        node.parent_role = group.role;
        mapped.protected_prefix += 2;
      }
      remap[index] = mapped.nodes.size();
      mapped.nodes.push_back(node);
    }
    return mapped;
  };

  // Move the owner table out and append it again in the same order. This keeps
  // IDs stable while making add_owner revalidate every rewritten tree,
  // including its references to already reinserted lower owners.
  std::vector<MaintainedOwner> owners = std::move(input.owners());
  input.owners().clear();
  input.reserve_owners(owners.size());
  for (MaintainedOwner &owner : owners) {
    owner.incoming = normalized_tree(owner.incoming, false);
    owner.outgoing = normalized_tree(owner.outgoing, true);
    input.add_owner(std::move(owner));
  }

  for (const NegativeNormalizationGroup &group : groups) {
    for (std::size_t position = group.begin; position < group.end;
         ++position) {
      const EdgeId id = to_group[position].second;
      WorkEdge &edge = input.edge(id);
      const std::uint64_t old_backward_history_birth =
          edge.backward_history_birth;
      edge.from = group.exit;
      edge.weight = checked_weight_sub(edge.weight, group.minimum);
      edge.managed_owner = kNoOwner;
      edge.negative_hop = false;
      // The residual is the last arc of every represented path. Its new tail
      // is fresh, while the old head-side certificate remains causal.
      edge.forward_history_birth = input.count_forward(edge.from);
      edge.backward_history_birth = old_backward_history_birth;
    }
    // The shared prefix is the first arc of every grouped path. The earliest
    // surviving tail-side birth covers every represented parallel/destination
    // occurrence; taking the minimum cannot exceed their old total history.
    input.add_edge(
        group.tail, group.entry, 0, group.role, kNoOwner, {},
        CoreHistoryBirth{group.minimum_forward_history_birth,
                         input.count_backward(group.entry)});
    // Both endpoints of the synthetic center are new, so it carries no
    // pre-normalization history.
    input.add_edge(group.entry, group.exit, group.minimum, group.role);
  }
  return input;
}

using HeapEntry = std::pair<Weight, Vertex>;

[[nodiscard]] std::size_t checked_size_add(std::size_t left,
                                           std::size_t right,
                                           const char *description) {
  if (right > std::numeric_limits<std::size_t>::max() - left) {
    throw std::overflow_error(description);
  }
  return left + right;
}

[[nodiscard]] std::size_t checked_size_mul(std::size_t left,
                                           std::size_t right,
                                           const char *description) {
  if (left != 0 &&
      right > std::numeric_limits<std::size_t>::max() / left) {
    throw std::overflow_error(description);
  }
  return left * right;
}

void add_counter(std::uint64_t &counter, std::uint64_t amount,
                 const char *description) {
  if (std::numeric_limits<std::uint64_t>::max() - counter < amount) {
    throw std::overflow_error(description);
  }
  counter += amount;
}

// The visible negative-hop arcs. A layered relaxation only ever reads these,
// so hoisting them out of the layer loop replaces |E| scans per layer with
// |E_hop| scans; the hop set is frozen for the whole search.
[[nodiscard]] std::vector<EdgeId> hop_edges(const WorkGraph &graph,
                                            EdgeView view) {
  std::vector<EdgeId> result;
  for (EdgeId id = 0; id < graph.edge_count(); ++id) {
    const WorkEdge &edge = graph.edge(id);
    if (edge.negative_hop && visible(edge, view)) {
      result.push_back(id);
    }
  }
  return result;
}

// Closes labels under the visible nonnegative arcs.
//
// `dirty` names the vertices whose labels moved since the last closure. It is
// valid exactly when the labels were already closed before those moves: a
// closed labelling satisfies d(v) <= d(u) + w(u,v) on every visible
// nonnegative arc, so a label can only improve along a path that starts at a
// moved vertex. Passing nullptr re-seeds from every finite vertex, which is
// what an unclosed initial labelling needs.
void close_nonnegative(const WorkGraph &graph, Labels &labels, EdgeView view,
                       AlmostLinearStats &stats,
                       const std::vector<Vertex> *dirty = nullptr,
                       bool reverse = false) {
  std::priority_queue<HeapEntry, std::vector<HeapEntry>,
                      std::greater<HeapEntry>>
      queue;
  if (dirty == nullptr) {
    for (Vertex vertex = 0; vertex < graph.vertex_count(); ++vertex) {
      if (labels.finite[vertex]) {
        queue.emplace(labels.distance[vertex], vertex);
      }
    }
  } else {
    for (const Vertex vertex : *dirty) {
      if (labels.finite[vertex]) {
        queue.emplace(labels.distance[vertex], vertex);
      }
    }
  }

  while (!queue.empty()) {
    const auto [key, vertex] = queue.top();
    queue.pop();
    if (!labels.finite[vertex] || key != labels.distance[vertex]) {
      continue;
    }
    const EdgeIdRange adjacent =
        reverse ? graph.incoming_edges(vertex)
                : graph.outgoing_edges(vertex);
    for (const EdgeId id : adjacent) {
      add_counter(stats.edge_scans, 1, "edge-scan counter overflow");
      const WorkEdge &edge = graph.edge(id);
      if (!visible(edge, view) || edge.negative_hop) {
        continue;
      }
      if (edge.weight < 0) {
        throw std::logic_error(
            "non-hop edge is negative during Dijkstra closure");
      }
      const Weight candidate = checked_weight_add(key, edge.weight);
      const Vertex next = reverse ? edge.from : edge.to;
      if (!labels.finite[next] || candidate < labels.distance[next]) {
        labels.finite[next] = true;
        labels.distance[next] = candidate;
        queue.emplace(candidate, next);
      }
    }
  }
}

[[nodiscard]] Labels seeded_labels(const WorkGraph &graph,
                                  const std::vector<Seed> &seeds) {
  Labels result;
  result.distance.assign(graph.vertex_count(), 0);
  result.finite.assign(graph.vertex_count(), false);
  for (const Seed &seed : seeds) {
    if (seed.vertex >= graph.vertex_count()) {
      throw std::out_of_range("distance seed is outside the graph");
    }
    if (!result.finite[seed.vertex] ||
        seed.distance < result.distance[seed.vertex]) {
      result.finite[seed.vertex] = true;
      result.distance[seed.vertex] = seed.distance;
    }
  }
  return result;
}

// Universal-source instances seed every vertex with the same label.  Such a
// labelling is already closed under the visible nonnegative arcs: for every
// one of those arcs (u,v), d(v) = d(u) <= d(u) + w(u,v).  Running Dijkstra in
// that case would only push and pop every layered vertex without improving a
// label.  The fixing construction and the two universal hop tables both use
// exactly this case.
[[nodiscard]] bool uniformly_seeded(const Labels &labels) noexcept {
  if (labels.distance.empty() ||
      labels.distance.size() != labels.finite.size() ||
      !labels.finite.front()) {
    return false;
  }
  const Weight value = labels.distance.front();
  for (Vertex vertex = 1; vertex < labels.distance.size(); ++vertex) {
    if (!labels.finite[vertex] || labels.distance[vertex] != value) {
      return false;
    }
  }
  return true;
}

// One layer of the hop-bounded relaxation, in place.
//
// The paper's layer reads the previous layer and writes the next one, so the
// candidates are all read before any of them is applied; that makes the
// in-place form identical to copying the whole label vector per layer.
// `dirty` collects the vertices whose labels moved, which is what the
// following closure needs to re-seed from.
using HopCandidates = std::vector<std::pair<Vertex, Weight>>;

[[nodiscard]] bool relax_hop_layer(const WorkGraph &graph,
                                   const std::vector<EdgeId> &hops,
                                   Labels &labels, HopCandidates &scratch,
                                   std::vector<Vertex> &dirty,
                                   AlmostLinearStats &stats,
                                   bool reverse = false) {
  scratch.clear();
  dirty.clear();
  add_counter(stats.edge_scans, static_cast<std::uint64_t>(hops.size()),
              "edge-scan counter overflow");
  for (const EdgeId id : hops) {
    const WorkEdge &edge = graph.edge(id);
    const Vertex from = reverse ? edge.to : edge.from;
    const Vertex to = reverse ? edge.from : edge.to;
    if (!labels.finite[from]) {
      continue;
    }
    scratch.emplace_back(to,
                         checked_weight_add(labels.distance[from],
                                            edge.weight));
  }
  for (const auto &[vertex, candidate] : scratch) {
    if (!labels.finite[vertex] || candidate < labels.distance[vertex]) {
      labels.finite[vertex] = true;
      labels.distance[vertex] = candidate;
      dirty.push_back(vertex);
    }
  }
  return !dirty.empty();
}

// Hop-bounded relaxation state, shared by the single-answer and full-table
// callers. Layer k+1 is a function of layer k alone, so a layer that moves no
// label makes every later layer a repeat.
//
// A null seed list means the universal source: every vertex starts at 0. Such a
// labelling is already closed under the visible nonnegative arcs, since
// d(v) = d(u) <= d(u) + w(u,v) on each of them, so the initial Dijkstra pass
// would push and pop every vertex without moving anything. The fixing
// construction and both universal hop tables are exactly that case.
class HopRelaxation {
public:
  HopRelaxation(const WorkGraph &graph, const std::vector<Seed> *seeds,
                EdgeView view, AlmostLinearStats &stats, bool reverse,
                const std::vector<EdgeId> *known_hops)
      : graph_(graph), view_(view), stats_(stats), reverse_(reverse) {
    if (seeds == nullptr) {
      labels_.distance.assign(graph.vertex_count(), 0);
      labels_.finite.assign(graph.vertex_count(), true);
    } else {
      labels_ = seeded_labels(graph, *seeds);
    }
    if (seeds != nullptr && !uniformly_seeded(labels_)) {
      close_nonnegative(graph_, labels_, view_, stats_, nullptr, reverse_);
    } else {
      add_counter(stats_.uniform_initial_closures_skipped, 1,
                  "uniform-closure skip counter overflow");
    }
    if (known_hops == nullptr) {
      owned_hops_ = hop_edges(graph, view);
      hops_ = &owned_hops_;
    } else {
      hops_ = known_hops;
    }
  }

  [[nodiscard]] const Labels &labels() const noexcept { return labels_; }
  [[nodiscard]] Labels take_labels() noexcept { return std::move(labels_); }

  // Applies one hop layer, then re-closes from the labels that moved. False
  // means the labelling is already a fixed point.
  bool advance() {
    if (!relax_hop_layer(graph_, *hops_, labels_, scratch_, dirty_, stats_,
                         reverse_)) {
      return false;
    }
    close_nonnegative(graph_, labels_, view_, stats_, &dirty_, reverse_);
    return true;
  }

private:
  const WorkGraph &graph_;
  EdgeView view_;
  AlmostLinearStats &stats_;
  bool reverse_ = false;
  const std::vector<EdgeId> *hops_ = nullptr;
  std::vector<EdgeId> owned_hops_;
  Labels labels_;
  HopCandidates scratch_;
  std::vector<Vertex> dirty_;
};

[[nodiscard]] Labels
hop_bounded(const WorkGraph &graph, const std::vector<Seed> &seeds,
            std::size_t hop_bound, EdgeView view, AlmostLinearStats &stats,
            bool reverse = false,
            const std::vector<EdgeId> *known_hops = nullptr,
            bool universal_seed_set = false) {
  HopRelaxation relaxation(graph, universal_seed_set ? nullptr : &seeds, view,
                           stats, reverse, known_hops);
  for (std::size_t layer = 0; layer < hop_bound && relaxation.advance();
       ++layer) {
  }
  return relaxation.take_labels();
}

// The layer count the layered constructions actually need.
//
// A layer of G_strong or of the fixing instance G+ distinguishes one more
// negative hop. On a cycle-free instance, an optimal walk can be made simple,
// so it uses each frozen negative arc at most once; every later distance layer
// then duplicates layer |E_hop|. The cycle-free size analysis is the reason
// for this materialization clamp; negative-cycle reporting is a separate
// implementation extension. The configured h remains the proof's upper
// bound.
[[nodiscard]] std::size_t effective_hop_bound(const WorkGraph &graph,
                                              std::size_t hop_bound) {
  std::size_t hops = 0;
  for (const WorkEdge &edge : graph.edges()) {
    if (edge.negative_hop) {
      ++hops;
    }
  }
  return std::min(hop_bound, std::max<std::size_t>(hops, 1));
}

void observe_graph(const WorkGraph &graph, AlmostLinearStats &stats) {
  stats.peak_vertices = std::max(stats.peak_vertices, graph.vertex_count());
  stats.peak_edges = std::max(stats.peak_edges, graph.edge_count());
  stats.peak_maintenance_tree_nodes =
      std::max(stats.peak_maintenance_tree_nodes,
               graph.maintenance_node_count());
}

[[nodiscard]] std::vector<EdgeId>
actual_negative_edges(const WorkGraph &graph) {
  std::vector<EdgeId> result;
  for (EdgeId id = 0; id < graph.edge_count(); ++id) {
    const WorkEdge &edge = graph.edge(id);
    if (edge.role == EdgeRole::real && edge.weight < 0) {
      result.push_back(id);
    }
  }
  return result;
}

// The universal-source hop-bounded label vectors for layers 0..hop_bound.
// Only the distinct prefix is stored; `at` maps any layer index onto it, so
// both work and memory follow the number of layers that actually changed
// rather than hop_bound.
class HopTable {
public:
  HopTable(std::vector<Labels> distinct, std::size_t bound)
      : distinct_(std::move(distinct)), bound_(bound) {
    if (distinct_.empty()) {
      throw std::logic_error("hop table needs at least one layer");
    }
  }

  [[nodiscard]] const Labels &at(std::size_t layer) const {
    if (layer > bound_) {
      throw std::logic_error("hop-table layer is outside its bound");
    }
    return distinct_[std::min(layer, distinct_.size() - 1)];
  }

private:
  std::vector<Labels> distinct_;
  std::size_t bound_ = 0;
};

[[nodiscard]] HopTable universal_hop_tables(const WorkGraph &graph,
                                           std::size_t hop_bound,
                                           EdgeView view,
                                           AlmostLinearStats &stats,
                                           bool reverse = false) {
  HopRelaxation relaxation(graph, nullptr, view, stats, reverse, nullptr);
  std::vector<Labels> table{relaxation.labels()};
  for (std::size_t layer = 0; layer < hop_bound && relaxation.advance();
       ++layer) {
    table.push_back(relaxation.labels());
  }
  return HopTable(std::move(table), hop_bound);
}

[[nodiscard]] Weight reweighted_value(Weight weight, Weight from_potential,
                                      Weight to_potential) {
  return checked_weight_sub(checked_weight_add(weight, from_potential),
                            to_potential);
}

void apply_potential(WorkGraph &graph, const std::vector<Weight> &potential) {
  if (potential.size() != graph.vertex_count()) {
    throw std::logic_error("potential size does not match the graph");
  }
  for (WorkEdge &edge : graph.edges()) {
    edge.weight =
        reweighted_value(edge.weight, potential[edge.from], potential[edge.to]);
    if (!edge.negative_hop && edge.weight < 0) {
      throw std::logic_error(
          "recursive distance labels are not a valid potential");
    }
  }
  for (MaintainedOwner &owner : graph.owners()) {
    for (MaintainedTreeNode &node : owner.outgoing.nodes) {
      node.distance = checked_weight_add(
          node.distance,
          checked_weight_sub(potential[owner.root], potential[node.vertex]));
    }
    for (MaintainedTreeNode &node : owner.incoming.nodes) {
      node.distance = checked_weight_add(
          node.distance,
          checked_weight_sub(potential[node.vertex], potential[owner.root]));
    }
    owner.anchor_weight =
        reweighted_value(owner.anchor_weight, potential[owner.root],
                         potential[owner.negative_target]);
    owner.delta = checked_weight_add(
        owner.delta,
        checked_weight_sub(potential[owner.steiner], potential[owner.root]));
    if (owner.outgoing.protected_prefix < 2 ||
        owner.outgoing.nodes.size() < owner.outgoing.protected_prefix ||
        owner.outgoing.nodes[owner.outgoing.protected_prefix - 1].distance !=
            owner.anchor_weight ||
        owner.incoming.nodes.empty() ||
        owner.incoming.nodes.front().distance != 0) {
      throw std::logic_error("maintained tree labels lost their anchors");
    }
  }
}

// Distance array whose entries are validated by a search epoch, so starting a
// fresh search costs O(1) instead of clearing a vector sized like the graph.
// The layered paired searches use this directly: they read nothing but the
// distance and the two epoch bits, and paying for canonical-path state on every
// one of the (2h+3)n layered copies would dominate their memory.
class EpochDistances {
public:
  explicit EpochDistances(std::size_t vertex_count)
      : distance_(vertex_count, 0), seen_epoch_(vertex_count, 0),
        settled_epoch_(vertex_count, 0) {}

  void begin_search() {
    if (epoch_ == std::numeric_limits<std::uint64_t>::max()) {
      std::fill(seen_epoch_.begin(), seen_epoch_.end(), 0);
      std::fill(settled_epoch_.begin(), settled_epoch_.end(), 0);
      epoch_ = 1;
    } else {
      ++epoch_;
    }
  }

  [[nodiscard]] bool seen(Vertex vertex) const noexcept {
    return seen_epoch_[vertex] == epoch_;
  }

  [[nodiscard]] bool settled(Vertex vertex) const noexcept {
    return settled_epoch_[vertex] == epoch_;
  }

  [[nodiscard]] Weight distance(Vertex vertex) const {
    if (!seen(vertex)) {
      throw std::logic_error("requested an unseen search distance");
    }
    return distance_[vertex];
  }

  void set_distance(Vertex vertex, Weight distance) noexcept {
    seen_epoch_[vertex] = epoch_;
    distance_[vertex] = distance;
  }

  void mark_settled(Vertex vertex) noexcept {
    settled_epoch_[vertex] = epoch_;
  }

protected:
  [[nodiscard]] std::uint64_t epoch() const noexcept { return epoch_; }

private:
  std::vector<Weight> distance_;
  std::vector<std::uint64_t> seen_epoch_;
  std::vector<std::uint64_t> settled_epoch_;
  std::uint64_t epoch_ = 0;
};

// The exact threshold searches additionally carry the canonical incoming arc of
// each settled vertex: its isolation tag detects the failed-isolation event,
// and its parent link becomes an insertion-tree edge.
class CanonicalSearchWorkspace : public EpochDistances {
public:
  explicit CanonicalSearchWorkspace(std::size_t vertex_count)
      : EpochDistances(vertex_count), tag_(vertex_count),
        parent_(vertex_count, 0), parent_owner_(vertex_count, kNoOwner),
        parent_role_(vertex_count, EdgeRole::real),
        parent_arc_key_(vertex_count), parent_epoch_(vertex_count, 0),
        tree_index_(vertex_count, 0), tree_index_epoch_(vertex_count, 0) {}

  [[nodiscard]] const IsolationTag &tag(Vertex vertex) const {
    if (!seen(vertex)) {
      throw std::logic_error("requested an unseen sparse isolation tag");
    }
    return tag_[vertex];
  }

  using EpochDistances::set_distance;

  void set_distance(Vertex vertex, Weight distance, IsolationTag tag,
                    std::optional<Vertex> parent = std::nullopt,
                    OwnerId parent_owner = kNoOwner,
                    EdgeRole parent_role = EdgeRole::real,
                    CanonicalArcKey parent_arc_key = {}) noexcept {
    EpochDistances::set_distance(vertex, distance);
    tag_[vertex] = std::move(tag);
    if (parent.has_value()) {
      parent_epoch_[vertex] = epoch();
      parent_[vertex] = *parent;
      parent_owner_[vertex] = parent_owner;
      parent_role_[vertex] = parent_role;
      parent_arc_key_[vertex] = std::move(parent_arc_key);
    } else {
      parent_epoch_[vertex] = 0;
    }
  }

  [[nodiscard]] Vertex parent(Vertex vertex) const {
    require_parent(vertex);
    return parent_[vertex];
  }

  [[nodiscard]] OwnerId parent_owner(Vertex vertex) const {
    require_parent(vertex);
    return parent_owner_[vertex];
  }

  [[nodiscard]] EdgeRole parent_role(Vertex vertex) const {
    require_parent(vertex);
    return parent_role_[vertex];
  }

  [[nodiscard]] const CanonicalArcKey &parent_arc_key(Vertex vertex) const {
    require_parent(vertex);
    return parent_arc_key_[vertex];
  }

  void set_tree_index(Vertex vertex, std::size_t index) noexcept {
    tree_index_epoch_[vertex] = epoch();
    tree_index_[vertex] = index;
  }

  [[nodiscard]] std::size_t tree_index(Vertex vertex) const {
    if (tree_index_epoch_[vertex] != epoch()) {
      throw std::logic_error("tree parent was not materialized: vertex=" +
                             std::to_string(vertex));
    }
    return tree_index_[vertex];
  }

private:
  void require_parent(Vertex vertex) const {
    if (parent_epoch_[vertex] != epoch()) {
      throw std::logic_error("requested a sparse-tree root parent");
    }
  }

  std::vector<IsolationTag> tag_;
  std::vector<Vertex> parent_;
  std::vector<OwnerId> parent_owner_;
  std::vector<EdgeRole> parent_role_;
  std::vector<CanonicalArcKey> parent_arc_key_;
  std::vector<std::uint64_t> parent_epoch_;
  std::vector<std::size_t> tree_index_;
  std::vector<std::uint64_t> tree_index_epoch_;
};

using ThresholdSearch = std::vector<Vertex>;

[[nodiscard]] ThresholdSearch threshold_dijkstra(
    const WorkGraph &graph, Vertex source, Weight strict_upper_bound,
    CanonicalSearchWorkspace &workspace, AlmostLinearStats &stats,
    bool reverse = false) {
  ThresholdSearch result;
  workspace.begin_search();
  if (strict_upper_bound <= 0) {
    return result;
  }

  using CanonicalHeapEntry =
      std::tuple<Weight, IsolationTag, Vertex>;
  std::priority_queue<CanonicalHeapEntry,
                      std::vector<CanonicalHeapEntry>,
                      std::greater<CanonicalHeapEntry>>
      queue;
  workspace.set_distance(source, 0);
  queue.emplace(0, IsolationTag{}, source);

  while (!queue.empty()) {
    const auto [key, key_tag, vertex] = queue.top();
    queue.pop();
    if (workspace.settled(vertex) || !workspace.seen(vertex) ||
        key != workspace.distance(vertex) ||
        key_tag != workspace.tag(vertex)) {
      continue;
    }
    if (key >= strict_upper_bound) {
      continue;
    }
    workspace.mark_settled(vertex);
    result.push_back(vertex);
    const EdgeIdRange adjacent =
        reverse ? graph.incoming_edges(vertex)
                : graph.outgoing_edges(vertex);
    for (const EdgeId id : adjacent) {
      add_counter(stats.edge_scans, 1, "edge-scan counter overflow");
      const WorkEdge &edge = graph.edge(id);
      if (edge.role == EdgeRole::auxiliary || edge.negative_hop) {
        continue;
      }
      const Vertex next = reverse ? edge.from : edge.to;
      if (workspace.settled(next)) {
        continue;
      }
      if (edge.weight < 0) {
        throw std::logic_error("negative edge in a zero-hop threshold search");
      }
      const Weight candidate = checked_weight_add(key, edge.weight);
      const IsolationTag candidate_tag = key_tag + edge.tag;
      if (candidate >= strict_upper_bound) {
        continue;
      }
      const CanonicalArcKey candidate_arc = canonical_arc_key(
          edge.from, edge.to, edge.tag, edge.role, edge.managed_owner);
      if (workspace.seen(next) && next != source &&
          candidate == workspace.distance(next) &&
          candidate_tag == workspace.tag(next) &&
          candidate_arc != workspace.parent_arc_key(next)) {
        throw IsolationCollision();
      }
      const bool improves =
          !workspace.seen(next) ||
          candidate < workspace.distance(next) ||
          (candidate == workspace.distance(next) &&
           candidate_tag < workspace.tag(next));
      if (improves) {
        workspace.set_distance(next, candidate, candidate_tag, vertex,
                               edge.managed_owner, edge.role, candidate_arc);
        queue.emplace(candidate, candidate_tag, next);
      }
    }
  }
  return result;
}

struct MaintainedEdge {
  Vertex from = 0;
  Vertex to = 0;
  Weight weight = 0;
  OwnerId owner = kNoOwner;
  IsolationTag tag;
};

using PathId = std::size_t;
constexpr PathId kEmptyPath =
    std::numeric_limits<PathId>::max();
constexpr PathId kInvalidPath =
    std::numeric_limits<PathId>::max() - 1;

struct OldBoundary {
  Vertex vertex = 0;
  Weight weight = 0;
  IsolationTag tag;
  bool alive = true;
  bool replacement_ready = false;
  PathId replacement = kInvalidPath;
};

struct ManagedEdgeKey {
  OwnerId owner = kNoOwner;
  Vertex from = 0;
  Vertex to = 0;
  Weight weight = 0;
  IsolationTag tag;

  [[nodiscard]] bool operator<(const ManagedEdgeKey &other) const noexcept {
    return std::tie(owner, from, to, weight, tag) <
           std::tie(other.owner, other.from, other.to, other.weight, other.tag);
  }
};

struct BoundaryIdentity {
  OwnerId owner = kNoOwner;
  bool outgoing = false;
  Vertex endpoint = 0;

  [[nodiscard]] bool operator<(const BoundaryIdentity &other) const noexcept {
    return std::tie(owner, outgoing, endpoint) <
           std::tie(other.owner, other.outgoing, other.endpoint);
  }
};

struct BoundaryLabel {
  Weight input_weight = 0;
  IsolationTag input_tag;
  bool existed_on_input = false;
  bool observed_in_tree = false;
  std::optional<Weight> rebuilt_weight;
  IsolationTag rebuilt_tag;
};

struct ReplacementSnapshot {
  MaintainedTree tree;
  std::vector<std::size_t> depth;
  std::vector<std::vector<std::size_t>> up;
  std::vector<std::size_t> tin;
  std::vector<std::size_t> tout;
  std::vector<PathId> parent_path;
  std::vector<bool> parent_changed;
  std::vector<Weight> resolved_distance;
  std::vector<IsolationTag> resolved_tag;
  std::vector<std::size_t> invalid_prefix;
  bool outgoing = false;
};

enum class ReplacementPathKind : std::uint8_t {
  arc,
  range,
  concat,
};

struct ReplacementPath {
  ReplacementPathKind kind = ReplacementPathKind::arc;
  PhysicalTreeArc arc;
  std::size_t snapshot = 0;
  std::size_t ancestor = kNoTreeNode;
  std::size_t leaf = kNoTreeNode;
  PathId left = kEmptyPath;
  PathId right = kEmptyPath;
  Vertex from = 0;
  Vertex to = 0;
  Weight weight = 0;
  IsolationTag tag;
};

struct ReplacementArena {
  std::vector<ReplacementSnapshot> snapshots;
  std::vector<ReplacementPath> paths;
  std::map<ManagedEdgeKey, PathId> by_edge;
  // A managed edge carries its owner's fresh offset plus the aggregate tag of
  // the exact insertion-tree path it represents. Reusing that affine path tag
  // lets an equal-weight replacement preserve the full canonical
  // (weight, tag) label, rather than only its integer component.
  std::map<BoundaryIdentity, BoundaryLabel> boundary_labels;
};

void register_existing_boundary_labels(const WorkGraph &input,
                                       ReplacementArena &arena) {
  for (const WorkEdge &edge : input.edges()) {
    if (edge.managed_owner == kNoOwner) {
      continue;
    }
    if (edge.managed_owner >= input.owner_count()) {
      throw std::logic_error("managed boundary has no owner");
    }
    const MaintainedOwner &owner = input.owner(edge.managed_owner);
    const bool leaves_steiner = edge.from == owner.steiner;
    const bool enters_steiner = edge.to == owner.steiner;
    if (leaves_steiner == enters_steiner || edge.weight < 0 ||
        edge.role != EdgeRole::real) {
      throw std::logic_error(
          "managed edge is not a nonnegative owner boundary");
    }
    const BoundaryIdentity identity{
        edge.managed_owner, leaves_steiner,
        leaves_steiner ? edge.to : edge.from};
    const auto [position, inserted] = arena.boundary_labels.emplace(
        identity,
        BoundaryLabel{
            edge.weight, edge.tag, true, false, std::nullopt, {}});
    if (!inserted) {
      (void)position;
      throw std::logic_error(
          "an owner has duplicate managed boundary edges");
    }
  }
}

[[nodiscard]] IsolationTag
managed_boundary_tag(ReplacementArena &arena, OwnerId owner, bool outgoing,
                     Vertex endpoint, Weight weight,
                     const IsolationTag &path_tag) {
  const BoundaryIdentity identity{owner, outgoing, endpoint};
  auto found = arena.boundary_labels.find(identity);
  if (found != arena.boundary_labels.end()) {
    if (found->second.rebuilt_weight.has_value() &&
        *found->second.rebuilt_weight != weight) {
      throw std::logic_error(
          "one managed boundary identity has inconsistent weights");
    }
    if (found->second.rebuilt_weight.has_value()) {
      if (found->second.rebuilt_tag != path_tag) {
        throw std::logic_error(
          "one managed boundary identity has inconsistent path tags");
      }
      return found->second.rebuilt_tag;
    }
    // An old boundary and a new boundary may share endpoints without sharing
    // a label: if the old canonical branch is discarded, the same vertex can
    // become a new threshold leaf through another branch. References to the
    // old edge are resolved separately by their exact (weight,tag) key. Only
    // multiple uses of the new generation must agree with one another.
    found->second.rebuilt_weight = weight;
    found->second.rebuilt_tag = path_tag;
    return found->second.rebuilt_tag;
  }
  arena.boundary_labels.emplace(
      identity,
      BoundaryLabel{weight, path_tag, false, false, weight, path_tag});
  return path_tag;
}

// A Steiner boundary edge carries the owner's delta on the outgoing side and
// pays it back on the incoming side, so both maintenance passes derive its
// weight from a tree label the same way.
[[nodiscard]] Weight managed_boundary_weight(Weight tree_distance, Weight delta,
                                             bool outgoing,
                                             const char *context) {
  const Weight weight = outgoing ? checked_weight_add(tree_distance, delta)
                                 : checked_weight_sub(tree_distance, delta);
  if (weight < 0) {
    throw std::logic_error(context);
  }
  return weight;
}

void compact_tree(MaintainedTree &tree, const std::vector<bool> &keep) {
  if (keep.size() != tree.nodes.size()) {
    throw std::logic_error("tree compaction mask has the wrong size");
  }
  std::vector<std::size_t> remap(tree.nodes.size(), kNoTreeNode);
  std::vector<MaintainedTreeNode> compact;
  compact.reserve(tree.nodes.size());
  for (std::size_t index = 0; index < tree.nodes.size(); ++index) {
    if (!keep[index]) {
      continue;
    }
    remap[index] = compact.size();
    compact.push_back(tree.nodes[index]);
  }
  for (MaintainedTreeNode &node : compact) {
    if (node.parent != kNoTreeNode) {
      if (remap[node.parent] == kNoTreeNode) {
        throw std::logic_error("tree compaction removed a kept parent");
      }
      node.parent = remap[node.parent];
    }
  }
  tree.nodes = std::move(compact);
}

// Retains the protected prefix, every boundary leaf, and the ancestors that
// carry one; a node with no boundary below it can never be the parent of a
// live shortcut. `also_drop` marks nodes cut for an independent reason, whose
// descendants are unreachable regardless of their own boundary flag.
void retain_boundary_ancestors(MaintainedTree &tree,
                               const std::vector<bool> *also_drop,
                               std::uint64_t *pruned_counter) {
  const std::size_t prefix = tree.protected_prefix;
  std::vector<bool> keep(tree.nodes.size(), false);
  for (std::size_t index = 0; index < prefix; ++index) {
    keep[index] = true;
  }
  for (std::size_t index = prefix; index < tree.nodes.size(); ++index) {
    keep[index] = tree.nodes[index].boundary;
  }
  for (std::size_t index = tree.nodes.size(); index-- > prefix;) {
    if (keep[index]) {
      keep[tree.nodes[index].parent] = true;
    }
  }
  if (also_drop != nullptr) {
    for (std::size_t index = 0; index < keep.size(); ++index) {
      keep[index] = keep[index] && !(*also_drop)[index];
    }
  }
  if (pruned_counter != nullptr) {
    for (const bool retained : keep) {
      if (!retained) {
        add_counter(*pruned_counter, 1,
                    "maintenance prune counter overflow");
      }
    }
  }
  compact_tree(tree, keep);
}

[[nodiscard]] bool valid_path(PathId path) {
  return path != kInvalidPath;
}

[[nodiscard]] bool nonempty_path(PathId path) {
  return path != kEmptyPath && path != kInvalidPath;
}

[[nodiscard]] const ReplacementPath &
path_node(const ReplacementArena &arena, PathId path) {
  if (!nonempty_path(path) || path >= arena.paths.size()) {
    throw std::logic_error("invalid persistent replacement path");
  }
  return arena.paths[path];
}

[[nodiscard]] PathId make_arc_path(ReplacementArena &arena,
                                   const PhysicalTreeArc &arc) {
  const PathId id = arena.paths.size();
  arena.paths.push_back(ReplacementPath{
      ReplacementPathKind::arc, arc, 0, kNoTreeNode, kNoTreeNode,
      kEmptyPath, kEmptyPath, arc.from, arc.to, arc.weight, arc.tag});
  return id;
}

[[nodiscard]] PathId make_concat_path(ReplacementArena &arena,
                                      PathId left, PathId right) {
  if (!valid_path(left) || !valid_path(right)) {
    return kInvalidPath;
  }
  if (left == kEmptyPath) {
    return right;
  }
  if (right == kEmptyPath) {
    return left;
  }
  const ReplacementPath left_node = path_node(arena, left);
  const ReplacementPath right_node = path_node(arena, right);
  if (left_node.to != right_node.from) {
    throw std::logic_error(
        "persistent replacement paths do not concatenate");
  }
  const PathId id = arena.paths.size();
  arena.paths.push_back(ReplacementPath{
      ReplacementPathKind::concat, {}, 0, kNoTreeNode, kNoTreeNode,
      left, right, left_node.from, right_node.to,
      checked_weight_add(left_node.weight, right_node.weight),
      left_node.tag + right_node.tag});
  return id;
}

// The persistent replacement for one removed shortcut: the new nonnegative
// boundary arc followed by the exact lower path from that boundary to the old
// endpoint, concatenated in the tree's direction.
[[nodiscard]] PathId
managed_boundary_replacement(ReplacementArena &arena,
                             const MaintainedOwner &owner, OwnerId owner_id,
                             bool outgoing, Vertex boundary_vertex,
                             Weight boundary_weight,
                             const IsolationTag &boundary_path_tag,
                             PathId suffix) {
  const IsolationTag represented_tag =
      (outgoing ? owner.outgoing_tag_offset
                : owner.incoming_tag_offset) +
      boundary_path_tag;
  const IsolationTag tag =
      managed_boundary_tag(arena, owner_id, outgoing, boundary_vertex,
                           boundary_weight, represented_tag);
  const PhysicalTreeArc arc =
      outgoing
          ? PhysicalTreeArc{owner.steiner, boundary_vertex, boundary_weight,
                            owner_id, EdgeRole::real, tag}
          : PhysicalTreeArc{boundary_vertex, owner.steiner, boundary_weight,
                            owner_id, EdgeRole::real, tag};
  const PathId edge = make_arc_path(arena, arc);
  return outgoing ? make_concat_path(arena, edge, suffix)
                  : make_concat_path(arena, suffix, edge);
}

[[nodiscard]] std::size_t
lift_snapshot_node(const ReplacementSnapshot &snapshot,
                   std::size_t node, std::size_t steps) {
  if (node >= snapshot.tree.nodes.size()) {
    throw std::logic_error("snapshot lift starts outside its tree");
  }
  std::size_t bit = 0;
  while (steps != 0) {
    if ((steps & 1U) != 0) {
      if (bit >= snapshot.up.size()) {
        throw std::logic_error("snapshot lift exceeds its path index");
      }
      node = snapshot.up[bit][node];
    }
    steps >>= 1U;
    ++bit;
  }
  return node;
}

[[nodiscard]] PathId make_range_path(ReplacementArena &arena,
                                     std::size_t snapshot_index,
                                     std::size_t ancestor,
                                     std::size_t leaf) {
  if (snapshot_index >= arena.snapshots.size()) {
    throw std::logic_error("replacement range lost its snapshot");
  }
  const ReplacementSnapshot &snapshot =
      arena.snapshots[snapshot_index];
  if (ancestor >= snapshot.tree.nodes.size() ||
      leaf >= snapshot.tree.nodes.size() ||
      snapshot.depth[ancestor] > snapshot.depth[leaf] ||
      lift_snapshot_node(
          snapshot, leaf,
          snapshot.depth[leaf] - snapshot.depth[ancestor]) != ancestor) {
    throw std::logic_error(
        "replacement range endpoints are not ancestor and descendant");
  }
  if (ancestor == leaf) {
    return kEmptyPath;
  }
  if (snapshot.invalid_prefix[leaf] !=
      snapshot.invalid_prefix[ancestor]) {
    return kInvalidPath;
  }
  const Weight weight = checked_weight_sub(
      snapshot.resolved_distance[leaf],
      snapshot.resolved_distance[ancestor]);
  const IsolationTag tag =
      snapshot.resolved_tag[leaf] - snapshot.resolved_tag[ancestor];
  const MaintainedTreeNode &ancestor_node =
      snapshot.tree.nodes[ancestor];
  const MaintainedTreeNode &leaf_node = snapshot.tree.nodes[leaf];
  const Vertex from =
      snapshot.outgoing ? ancestor_node.vertex : leaf_node.vertex;
  const Vertex to =
      snapshot.outgoing ? leaf_node.vertex : ancestor_node.vertex;
  const PathId id = arena.paths.size();
  arena.paths.push_back(ReplacementPath{
      ReplacementPathKind::range, {}, snapshot_index, ancestor, leaf,
      kEmptyPath, kEmptyPath, from, to, weight, tag});
  return id;
}

struct PoppedPathArc {
  PhysicalTreeArc arc;
  PathId remaining = kEmptyPath;
};

[[nodiscard]] PoppedPathArc pop_path_front(ReplacementArena &arena,
                                           PathId path) {
  const ReplacementPath node = path_node(arena, path);
  if (node.kind == ReplacementPathKind::arc) {
    return PoppedPathArc{node.arc, kEmptyPath};
  }
  if (node.kind == ReplacementPathKind::concat) {
    PoppedPathArc popped = pop_path_front(arena, node.left);
    popped.remaining =
        make_concat_path(arena, popped.remaining, node.right);
    return popped;
  }

  const ReplacementSnapshot &snapshot =
      arena.snapshots[node.snapshot];
  if (snapshot.outgoing) {
    const std::size_t child = lift_snapshot_node(
        snapshot, node.leaf,
        snapshot.depth[node.leaf] -
            snapshot.depth[node.ancestor] - 1);
    PoppedPathArc popped =
        pop_path_front(arena, snapshot.parent_path[child]);
    popped.remaining = make_concat_path(
        arena, popped.remaining,
        make_range_path(arena, node.snapshot, child, node.leaf));
    return popped;
  }

  const std::size_t child = node.leaf;
  PoppedPathArc popped =
      pop_path_front(arena, snapshot.parent_path[child]);
  popped.remaining = make_concat_path(
      arena, popped.remaining,
      make_range_path(arena, node.snapshot, node.ancestor,
                      snapshot.tree.nodes[child].parent));
  return popped;
}

[[nodiscard]] PoppedPathArc pop_path_back(ReplacementArena &arena,
                                          PathId path) {
  const ReplacementPath node = path_node(arena, path);
  if (node.kind == ReplacementPathKind::arc) {
    return PoppedPathArc{node.arc, kEmptyPath};
  }
  if (node.kind == ReplacementPathKind::concat) {
    PoppedPathArc popped = pop_path_back(arena, node.right);
    popped.remaining =
        make_concat_path(arena, node.left, popped.remaining);
    return popped;
  }

  const ReplacementSnapshot &snapshot =
      arena.snapshots[node.snapshot];
  if (snapshot.outgoing) {
    const std::size_t child = node.leaf;
    PoppedPathArc popped =
        pop_path_back(arena, snapshot.parent_path[child]);
    popped.remaining = make_concat_path(
        arena,
        make_range_path(arena, node.snapshot, node.ancestor,
                        snapshot.tree.nodes[child].parent),
        popped.remaining);
    return popped;
  }

  const std::size_t child = lift_snapshot_node(
      snapshot, node.leaf,
      snapshot.depth[node.leaf] -
          snapshot.depth[node.ancestor] - 1);
  PoppedPathArc popped =
      pop_path_back(arena, snapshot.parent_path[child]);
  popped.remaining = make_concat_path(
      arena,
      make_range_path(arena, node.snapshot, child, node.leaf),
      popped.remaining);
  return popped;
}

[[nodiscard]] std::size_t
make_replacement_snapshot(ReplacementArena &arena,
                          const MaintainedTree &tree, bool outgoing) {
  ReplacementSnapshot snapshot;
  snapshot.tree = tree;
  snapshot.outgoing = outgoing;
  const std::size_t count = tree.nodes.size();
  snapshot.depth.assign(count, 0);
  snapshot.parent_path.assign(count, kEmptyPath);
  snapshot.parent_changed.assign(count, false);
  snapshot.resolved_distance.assign(count, 0);
  snapshot.resolved_tag.assign(count, IsolationTag{});
  snapshot.invalid_prefix.assign(count, 0);
  snapshot.tin.assign(count, 0);
  snapshot.tout.assign(count, 0);

  std::size_t levels = 1;
  std::size_t covered = 1;
  while (covered < std::max<std::size_t>(count, 1)) {
    if (covered > std::numeric_limits<std::size_t>::max() / 2) {
      throw std::overflow_error("snapshot path-index depth overflow");
    }
    covered *= 2;
    ++levels;
  }
  snapshot.up.assign(levels, std::vector<std::size_t>(count, 0));
  for (std::size_t index = 1; index < count; ++index) {
    const MaintainedTreeNode &node = tree.nodes[index];
    if (node.parent >= index) {
      throw std::logic_error(
          "replacement snapshot lost parent order");
    }
    snapshot.depth[index] = snapshot.depth[node.parent] + 1;
    snapshot.up[0][index] = node.parent;
    for (std::size_t level = 1; level < levels; ++level) {
      snapshot.up[level][index] =
          snapshot.up[level - 1][snapshot.up[level - 1][index]];
    }

    const PhysicalTreeArc physical =
        physical_tree_arc(tree, index, outgoing);
    PathId path = kEmptyPath;
    if (physical.managed_owner != kNoOwner) {
      const ManagedEdgeKey key{
          physical.managed_owner, physical.from, physical.to,
          physical.weight, physical.tag};
      const auto replacement = arena.by_edge.find(key);
      if (replacement != arena.by_edge.end()) {
        snapshot.parent_changed[index] = true;
        path = replacement->second;
      }
    }
    if (!snapshot.parent_changed[index]) {
      path = make_arc_path(arena, physical);
    }
    snapshot.parent_path[index] = path;
    snapshot.invalid_prefix[index] =
        snapshot.invalid_prefix[node.parent] +
        (valid_path(path) ? 0U : 1U);
    if (valid_path(path)) {
      if (path == kEmptyPath) {
        throw std::logic_error(
            "a tree parent link resolved to an empty path");
      }
      const ReplacementPath &resolved = path_node(arena, path);
      const Vertex expected_from =
          outgoing ? tree.nodes[node.parent].vertex : node.vertex;
      const Vertex expected_to =
          outgoing ? node.vertex : tree.nodes[node.parent].vertex;
      if (resolved.from != expected_from ||
          resolved.to != expected_to) {
        throw std::logic_error(
            "managed replacement changed physical endpoints");
      }
      snapshot.resolved_distance[index] = checked_weight_add(
          snapshot.resolved_distance[node.parent], resolved.weight);
      snapshot.resolved_tag[index] =
          snapshot.resolved_tag[node.parent] + resolved.tag;
    }
  }
  if (count != 0) {
    std::vector<std::vector<std::size_t>> children(count);
    for (std::size_t index = 1; index < count; ++index) {
      children[tree.nodes[index].parent].push_back(index);
    }
    struct DfsFrame {
      std::size_t node = 0;
      std::size_t next_child = 0;
    };
    std::vector<DfsFrame> stack;
    stack.push_back(DfsFrame{0, 0});
    std::size_t timer = 0;
    snapshot.tin[0] = timer++;
    while (!stack.empty()) {
      DfsFrame &frame = stack.back();
      if (frame.next_child == children[frame.node].size()) {
        snapshot.tout[frame.node] = timer;
        stack.pop_back();
        continue;
      }
      const std::size_t child =
          children[frame.node][frame.next_child++];
      snapshot.tin[child] = timer++;
      stack.push_back(DfsFrame{child, 0});
    }
  }
  const std::size_t index = arena.snapshots.size();
  arena.snapshots.push_back(std::move(snapshot));
  return index;
}


// Section 4.6 path replacements are persistent views. A splice exposes one
// physical arc at a time and runs Dijkstra on the sparse exposed union. Once
// a settled label reaches this owner's boundary, the unconsumed path is kept
// as a borrowed suffix for higher owners instead of being copied. Thus a
// length-L lower path whose first arc crosses K higher boundaries costs
// O(L + K polylog L), not O(KL).
void splice_tree(MaintainedTree &tree, const MaintainedOwner &owner,
                 OwnerId owner_id, bool outgoing,
                 std::vector<OldBoundary> &old_boundaries,
                 ReplacementArena &arena,
                 std::vector<std::size_t> &vertex_to_local,
                 AlmostLinearStats &stats) {
  if (tree.nodes.empty() || arena.by_edge.empty()) {
    return;
  }
  if (tree.protected_prefix == 0 ||
      tree.protected_prefix > tree.nodes.size()) {
    throw std::logic_error("invalid maintained-tree protected prefix");
  }

  bool has_replacement = false;
  for (std::size_t child = tree.protected_prefix;
       child < tree.nodes.size(); ++child) {
    const PhysicalTreeArc arc =
        physical_tree_arc(tree, child, outgoing);
    if (arc.managed_owner == kNoOwner) {
      continue;
    }
    const ManagedEdgeKey key{
        arc.managed_owner, arc.from, arc.to, arc.weight, arc.tag};
    if (arena.by_edge.find(key) != arena.by_edge.end()) {
      has_replacement = true;
      break;
    }
  }
  if (!has_replacement) {
    return;
  }

  const std::size_t snapshot_index =
      make_replacement_snapshot(arena, tree, outgoing);
  const ReplacementSnapshot &snapshot =
      arena.snapshots[snapshot_index];

  struct TraversalArc {
    std::size_t to = kNoTreeNode;
    Weight weight = 0;
    OwnerId managed_owner = kNoOwner;
    EdgeRole role = EdgeRole::real;
    Vertex physical_from = 0;
    Vertex physical_to = 0;
    IsolationTag tag;
  };
  struct LazyUse {
    PathId remaining = kInvalidPath;
    std::size_t changed_child = kNoTreeNode;
  };
  struct RangeBatch {
    std::size_t snapshot = 0;
    std::size_t current = kNoTreeNode;
    std::size_t group = 0;
    std::size_t begin = 0;
    std::size_t end = 0;
  };
  struct RangeEntry {
    std::size_t leaf = kNoTreeNode;
    std::size_t changed_child = kNoTreeNode;
    bool has_tail = false;
    RangeBatch tail;
  };
  struct CommonUse {
    PathId remaining = kInvalidPath;
    RangeBatch tail;
  };
  enum class EdgeOutcomeKind : std::uint8_t {
    pending,
    reached_child,
    threshold,
    discard,
  };
  struct EdgeOutcome {
    EdgeOutcomeKind kind = EdgeOutcomeKind::pending;
    std::size_t boundary_local = kNoTreeNode;
    PathId tail = kInvalidPath;
  };

  // One entry per vertex the splice has exposed so far: the tree's own vertices
  // plus whatever the replacement paths reach. Everything the local Dijkstra
  // and the lazy cursors need about a vertex lives here.
  struct Local {
    Vertex vertex = 0;
    Weight distance = 0;
    IsolationTag tag;
    std::size_t parent = kNoTreeNode;
    OwnerId parent_owner = kNoOwner;
    EdgeRole parent_role = EdgeRole::real;
    CanonicalArcKey parent_arc_key;
    std::size_t original_node = kNoTreeNode;
    bool finite = false;
    bool fixed = false;
    bool settled = false;
    bool boundary = false;
    std::vector<TraversalArc> adjacency;
    std::vector<LazyUse> launches;
    std::vector<LazyUse> continuations;
    std::vector<RangeBatch> range_batches;
    std::vector<CommonUse> common_continuations;
  };
  std::vector<Local> locals;
  const std::size_t vertex_count = vertex_to_local.size();
  std::vector<std::vector<RangeEntry>> range_groups;
  std::vector<std::pair<std::size_t, LazyUse>> late_individual;
  std::vector<std::pair<std::size_t, RangeBatch>> late_ranges;
  std::vector<std::pair<std::size_t, CommonUse>> late_common;

  const auto ensure_local = [&](Vertex vertex) {
    if (vertex >= vertex_count) {
      throw std::logic_error(
          "persistent replacement contains an invalid vertex");
    }
    if (vertex_to_local[vertex] != kNoTreeNode) {
      return std::pair{vertex_to_local[vertex], false};
    }
    const std::size_t local = locals.size();
    vertex_to_local[vertex] = local;
    locals.emplace_back();
    locals.back().vertex = vertex;
    return std::pair{local, true};
  };

  std::vector<std::size_t> original_local(tree.nodes.size(),
                                          kNoTreeNode);
  for (std::size_t index = 0; index < tree.nodes.size(); ++index) {
    const auto [local, inserted] =
        ensure_local(tree.nodes[index].vertex);
    if (!inserted) {
      throw std::logic_error(
          "maintained insertion tree repeats a vertex");
    }
    original_local[index] = local;
    locals[local].original_node = index;
  }

  std::vector<EdgeOutcome> outcome(tree.nodes.size());
  for (std::size_t child = tree.protected_prefix;
       child < tree.nodes.size(); ++child) {
    const MaintainedTreeNode &node = tree.nodes[child];
    if (node.parent >= child) {
      throw std::logic_error(
          "maintained insertion tree lost parent order");
    }
    if (snapshot.parent_changed[child]) {
      const PathId replacement = snapshot.parent_path[child];
      if (!valid_path(replacement)) {
        outcome[child].kind = EdgeOutcomeKind::discard;
      } else {
        add_counter(stats.maintenance_tree_arc_splices, 1,
                    "maintenance splice counter overflow");
        locals[original_local[node.parent]].launches.push_back(
            LazyUse{replacement, child});
      }
      continue;
    }
    const PhysicalTreeArc physical =
        physical_tree_arc(tree, child, outgoing);
    if (physical.weight < 0) {
      throw std::logic_error(
          "a replaceable insertion-tree arc became negative");
    }
    locals[original_local[node.parent]].adjacency.push_back(TraversalArc{
        original_local[child], physical.weight,
        physical.managed_owner, physical.role,
        physical.from, physical.to, physical.tag});
  }

  // A deterministic arc order keeps the canonical tie-break reproducible.
  for (Local &entry : locals) {
    std::sort(entry.adjacency.begin(), entry.adjacency.end(),
              [&](const TraversalArc &left, const TraversalArc &right) {
                return std::tie(locals[left.to].vertex, left.weight, left.tag,
                                left.managed_owner, left.role,
                                left.physical_from, left.physical_to) <
                       std::tie(locals[right.to].vertex, right.weight,
                                right.tag, right.managed_owner, right.role,
                                right.physical_from, right.physical_to);
              });
  }

  using SpliceHeapEntry = std::tuple<Weight, IsolationTag, std::size_t>;
  std::priority_queue<SpliceHeapEntry, std::vector<SpliceHeapEntry>,
                      std::greater<SpliceHeapEntry>>
      queue;
  for (std::size_t index = 0; index < tree.protected_prefix; ++index) {
    const std::size_t local = original_local[index];
    locals[local].fixed = true;
    locals[local].finite = true;
    locals[local].distance = tree.nodes[index].distance;
    locals[local].tag = tree.nodes[index].tag;
  }
  const std::size_t anchor =
      original_local[tree.protected_prefix - 1];
  queue.emplace(locals[anchor].distance, locals[anchor].tag, anchor);

  const auto relax = [&](std::size_t from,
                         const TraversalArc &arc) {
    if (arc.to >= locals.size() || arc.weight < 0 ||
        locals[arc.to].fixed || locals[arc.to].settled) {
      return;
    }
    const Weight candidate =
        checked_weight_add(locals[from].distance, arc.weight);
    const IsolationTag candidate_tag = locals[from].tag + arc.tag;
    const CanonicalArcKey candidate_parent =
        canonical_arc_key(arc.physical_from, arc.physical_to, arc.tag,
                          arc.role, arc.managed_owner);
    if (locals[arc.to].finite && candidate == locals[arc.to].distance &&
        candidate_tag == locals[arc.to].tag &&
        candidate_parent != locals[arc.to].parent_arc_key) {
      throw IsolationCollision();
    }
    if (!locals[arc.to].finite || candidate < locals[arc.to].distance ||
        (candidate == locals[arc.to].distance &&
         candidate_tag < locals[arc.to].tag)) {
      locals[arc.to].finite = true;
      locals[arc.to].distance = candidate;
      locals[arc.to].tag = candidate_tag;
      locals[arc.to].parent = from;
      locals[arc.to].parent_owner = arc.managed_owner;
      locals[arc.to].parent_role = arc.role;
      locals[arc.to].parent_arc_key = candidate_parent;
      queue.emplace(candidate, candidate_tag, arc.to);
    }
  };

  const auto advance = [&](std::size_t from, const LazyUse &use) {
    if (use.changed_child >= tree.nodes.size() ||
        !nonempty_path(use.remaining)) {
      throw std::logic_error("invalid lazy replacement cursor");
    }
    PoppedPathArc popped =
        outgoing ? pop_path_front(arena, use.remaining)
                 : pop_path_back(arena, use.remaining);
    const Vertex traversal_from =
        outgoing ? popped.arc.from : popped.arc.to;
    const Vertex traversal_to =
        outgoing ? popped.arc.to : popped.arc.from;
    if (traversal_from != locals[from].vertex ||
        popped.arc.weight < 0) {
      throw std::logic_error(
          "lazy replacement is not a nonnegative tree path");
    }
    const bool intersects =
        vertex_to_local[traversal_to] != kNoTreeNode;
    const auto [to, inserted] = ensure_local(traversal_to);
    (void)inserted;
    const Weight candidate =
        checked_weight_add(locals[from].distance, popped.arc.weight);
    const IsolationTag candidate_tag = locals[from].tag + popped.arc.tag;
    relax(from, TraversalArc{
                    to, popped.arc.weight,
                    popped.arc.managed_owner, popped.arc.role,
                    popped.arc.from, popped.arc.to, popped.arc.tag});

    EdgeOutcome &edge_outcome = outcome[use.changed_child];
    if (popped.remaining == kEmptyPath) {
      if (traversal_to !=
          tree.nodes[use.changed_child].vertex) {
        throw std::logic_error(
            "lazy replacement changed its endpoint");
      }
      edge_outcome.kind = EdgeOutcomeKind::reached_child;
      return;
    }
    if (intersects && locals[to].settled) {
      if (candidate < locals[to].distance ||
          (candidate == locals[to].distance && candidate_tag < locals[to].tag)) {
        throw std::logic_error(
            "lazy edge improved an already settled label");
      }
      // Keep the shorter canonical prefix and continue this physical suffix.
      // Dropping a strictly worse prefix would also drop suffix arcs that may
      // be the only route to the changed child.
      late_individual.emplace_back(
          to, LazyUse{popped.remaining, use.changed_child});
      return;
    }
    locals[to].continuations.push_back(
        LazyUse{popped.remaining, use.changed_child});
  };

  const auto set_batch_outcome =
      [&](const RangeBatch &batch, EdgeOutcomeKind kind,
          std::size_t boundary_local, PathId common_tail) {
        struct PendingOutcome {
          RangeBatch batch;
          PathId common = kInvalidPath;
        };
        std::vector<PendingOutcome> pending;
        pending.push_back(PendingOutcome{batch, common_tail});
        while (!pending.empty()) {
          const PendingOutcome current = pending.back();
          pending.pop_back();
          if (current.batch.group >= range_groups.size()) {
            throw std::logic_error(
                "lazy range batch lost its entries");
          }
          const std::vector<RangeEntry> &entries =
              range_groups[current.batch.group];
          if (current.batch.end > entries.size() ||
              current.batch.begin > current.batch.end) {
            throw std::logic_error(
                "invalid lazy range-batch slice");
          }
          for (std::size_t position = current.batch.begin;
               position < current.batch.end; ++position) {
            const RangeEntry &entry = entries[position];
            PathId accumulated = kInvalidPath;
            if (kind == EdgeOutcomeKind::threshold) {
              const PathId range = make_range_path(
                  arena, current.batch.snapshot,
                  current.batch.current, entry.leaf);
              accumulated =
                  outgoing
                      ? make_concat_path(
                            arena, current.common, range)
                      : make_concat_path(
                            arena, range, current.common);
            }
            if (entry.has_tail) {
              pending.push_back(
                  PendingOutcome{entry.tail, accumulated});
              continue;
            }
            EdgeOutcome &edge_outcome =
                outcome[entry.changed_child];
            edge_outcome.kind = kind;
            edge_outcome.boundary_local = boundary_local;
            edge_outcome.tail =
                kind == EdgeOutcomeKind::threshold
                    ? accumulated
                    : kInvalidPath;
          }
        }
      };

  const auto advance_common =
      [&](std::size_t from, const CommonUse &use) {
        if (!nonempty_path(use.remaining)) {
          throw std::logic_error("invalid shared replacement cursor");
        }
        PoppedPathArc popped =
            outgoing ? pop_path_front(arena, use.remaining)
                     : pop_path_back(arena, use.remaining);
        const Vertex traversal_from =
            outgoing ? popped.arc.from : popped.arc.to;
        const Vertex traversal_to =
            outgoing ? popped.arc.to : popped.arc.from;
        if (traversal_from != locals[from].vertex ||
            popped.arc.weight < 0) {
          throw std::logic_error(
              "shared replacement is not a nonnegative path");
        }
        const bool intersects =
            vertex_to_local[traversal_to] != kNoTreeNode;
        const auto [to, inserted] = ensure_local(traversal_to);
        (void)inserted;
        const Weight candidate =
            checked_weight_add(locals[from].distance, popped.arc.weight);
        const IsolationTag candidate_tag = locals[from].tag + popped.arc.tag;
        relax(from, TraversalArc{
                        to, popped.arc.weight,
                        popped.arc.managed_owner, popped.arc.role,
                        popped.arc.from, popped.arc.to, popped.arc.tag});
        if (popped.remaining == kEmptyPath) {
          const ReplacementSnapshot &tail_snapshot =
              arena.snapshots[use.tail.snapshot];
          if (traversal_to !=
              tail_snapshot.tree.nodes[use.tail.current].vertex) {
            throw std::logic_error(
                "shared replacement changed its endpoint");
          }
          if (intersects && locals[to].settled) {
            if (candidate < locals[to].distance ||
                (candidate == locals[to].distance && candidate_tag < locals[to].tag)) {
              throw std::logic_error(
                  "shared edge improved a settled label");
            }
            late_ranges.emplace_back(to, use.tail);
          } else {
            locals[to].range_batches.push_back(use.tail);
          }
          return;
        }
        if (intersects && locals[to].settled) {
          if (candidate < locals[to].distance ||
              (candidate == locals[to].distance && candidate_tag < locals[to].tag)) {
            throw std::logic_error(
                "shared edge improved a settled label");
          }
          late_common.emplace_back(
              to, CommonUse{popped.remaining, use.tail});
          return;
        }
        locals[to].common_continuations.push_back(
            CommonUse{popped.remaining, use.tail});
      };

  const auto crosses_boundary = [&](std::size_t local) {
    return !locals[local].fixed &&
           (outgoing
                ? locals[local].distance >=
                      checked_weight_sub(0, owner.delta)
                : locals[local].distance >= owner.delta);
  };
  const auto expand_range_batch =
      [&](std::size_t local, const RangeBatch &batch) {
        if (batch.snapshot >= arena.snapshots.size() ||
            batch.group >= range_groups.size()) {
          throw std::logic_error("invalid shared range batch");
        }
        const ReplacementSnapshot &range_snapshot =
            arena.snapshots[batch.snapshot];
        const std::vector<RangeEntry> &entries =
            range_groups[batch.group];
        if (batch.current >= range_snapshot.tree.nodes.size() ||
            batch.end > entries.size() ||
            batch.begin > batch.end ||
            range_snapshot.tree.nodes[batch.current].vertex !=
                locals[local].vertex) {
          throw std::logic_error(
              "shared range batch is at the wrong vertex");
        }

        std::size_t begin = batch.begin;
        while (begin < batch.end) {
          const RangeEntry &first = entries[begin];
          if (first.leaf == batch.current) {
            if (first.has_tail) {
              late_ranges.emplace_back(local, first.tail);
            } else {
              outcome[first.changed_child].kind =
                  EdgeOutcomeKind::reached_child;
            }
            ++begin;
            continue;
          }
          if (first.leaf >= range_snapshot.tree.nodes.size() ||
              range_snapshot.depth[first.leaf] <=
                  range_snapshot.depth[batch.current]) {
            throw std::logic_error(
                "shared range leaf left its ancestor");
          }
          const std::size_t child = lift_snapshot_node(
              range_snapshot, first.leaf,
              range_snapshot.depth[first.leaf] -
                  range_snapshot.depth[batch.current] - 1);
          std::size_t low = begin + 1;
          std::size_t high = batch.end;
          while (low < high) {
            const std::size_t middle = low + (high - low) / 2;
            if (range_snapshot.tin[entries[middle].leaf] <
                range_snapshot.tout[child]) {
              low = middle + 1;
            } else {
              high = middle;
            }
          }
          const std::size_t end = low;
          const RangeBatch tail{
              batch.snapshot, child, batch.group, begin, end};
          const PathId prefix =
              range_snapshot.parent_path[child];
          if (!nonempty_path(prefix)) {
            set_batch_outcome(
                tail, EdgeOutcomeKind::discard,
                kNoTreeNode, kInvalidPath);
          } else {
            locals[local].common_continuations.push_back(
                CommonUse{prefix, tail});
          }
          begin = end;
        }
      };
  const auto process_common_uses =
      [&](std::size_t local, std::vector<CommonUse> work) {
        while (!work.empty()) {
          std::map<std::pair<std::size_t, std::size_t>,
                   std::vector<RangeEntry>>
              grouped;
          for (const CommonUse &use : work) {
            const ReplacementPath node =
                path_node(arena, use.remaining);
            if (node.kind == ReplacementPathKind::range) {
              const ReplacementSnapshot &range_snapshot =
                  arena.snapshots[node.snapshot];
              if (range_snapshot.outgoing == outgoing &&
                  range_snapshot.tree.nodes[node.ancestor].vertex ==
                      locals[local].vertex) {
                grouped[{node.snapshot, node.ancestor}]
                    .push_back(RangeEntry{
                        node.leaf, kNoTreeNode, true, use.tail});
                continue;
              }
            }
            advance_common(local, use);
          }
          for (auto &[key, entries] : grouped) {
            const ReplacementSnapshot &range_snapshot =
                arena.snapshots[key.first];
            std::sort(entries.begin(), entries.end(),
                      [&](const RangeEntry &left,
                          const RangeEntry &right) {
                        return range_snapshot.tin[left.leaf] <
                               range_snapshot.tin[right.leaf];
                      });
            const std::size_t group = range_groups.size();
            range_groups.push_back(std::move(entries));
            expand_range_batch(
                local,
                RangeBatch{key.first, key.second, group, 0,
                           range_groups[group].size()});
          }
          work = std::move(locals[local].common_continuations);
          locals[local].common_continuations.clear();
        }
      };
  const auto drain_late_work = [&]() {
    std::size_t individual_index = 0;
    std::size_t range_index = 0;
    std::size_t common_index = 0;
    while (individual_index < late_individual.size() ||
           range_index < late_ranges.size() ||
           common_index < late_common.size()) {
      if (individual_index < late_individual.size()) {
        const auto [local, use] =
            late_individual[individual_index++];
        if (locals[local].boundary) {
          EdgeOutcome &edge_outcome =
              outcome[use.changed_child];
          edge_outcome.kind = EdgeOutcomeKind::threshold;
          edge_outcome.boundary_local = local;
          edge_outcome.tail = use.remaining;
        } else {
          advance(local, use);
        }
        continue;
      }
      if (range_index < late_ranges.size()) {
        const auto [local, batch] =
            late_ranges[range_index++];
        if (locals[local].boundary) {
          set_batch_outcome(
              batch, EdgeOutcomeKind::threshold,
              local, kEmptyPath);
        } else {
          expand_range_batch(local, batch);
          std::vector<CommonUse> generated =
              std::move(locals[local].common_continuations);
          for (const CommonUse &use : generated) {
            late_common.emplace_back(local, use);
          }
        }
        continue;
      }
      std::map<std::size_t, std::vector<CommonUse>> grouped_common;
      const std::size_t available = late_common.size();
      while (common_index < available) {
        auto [local, use] = late_common[common_index++];
        grouped_common[local].push_back(std::move(use));
      }
      for (auto &[local, uses] : grouped_common) {
        if (locals[local].boundary) {
          for (const CommonUse &use : uses) {
            set_batch_outcome(
                use.tail, EdgeOutcomeKind::threshold,
                local, use.remaining);
          }
        } else {
          process_common_uses(local, std::move(uses));
        }
      }
    }
    late_individual.clear();
    late_ranges.clear();
    late_common.clear();
  };

  std::vector<std::size_t> settlement_order;
  settlement_order.reserve(tree.nodes.size());
  while (!queue.empty()) {
    const auto [key, key_tag, local] = queue.top();
    queue.pop();
    if (locals[local].settled || !locals[local].finite ||
        locals[local].distance != key || locals[local].tag != key_tag) {
      continue;
    }
    locals[local].settled = true;
    settlement_order.push_back(local);

    if (crosses_boundary(local)) {
      locals[local].boundary = true;
      for (const LazyUse &use : locals[local].continuations) {
        EdgeOutcome &edge_outcome =
            outcome[use.changed_child];
        edge_outcome.kind = EdgeOutcomeKind::threshold;
        edge_outcome.boundary_local = local;
        edge_outcome.tail = use.remaining;
      }
      for (const RangeBatch &batch : locals[local].range_batches) {
        set_batch_outcome(
            batch, EdgeOutcomeKind::threshold, local, kEmptyPath);
      }
      for (const CommonUse &use :
           locals[local].common_continuations) {
        set_batch_outcome(
            use.tail, EdgeOutcomeKind::threshold,
            local, use.remaining);
      }
      continue;
    }

    for (const TraversalArc &arc : locals[local].adjacency) {
      relax(local, arc);
    }
    for (const LazyUse &use : locals[local].launches) {
      advance(local, use);
    }
    std::vector<LazyUse> pending =
        std::move(locals[local].continuations);
    std::map<std::pair<std::size_t, std::size_t>,
             std::vector<RangeEntry>>
        grouped_ranges;
    for (const LazyUse &use : pending) {
      const ReplacementPath node =
          path_node(arena, use.remaining);
      if (node.kind == ReplacementPathKind::range) {
        const ReplacementSnapshot &range_snapshot =
            arena.snapshots[node.snapshot];
        if (range_snapshot.outgoing == outgoing &&
            range_snapshot.tree.nodes[node.ancestor].vertex ==
                locals[local].vertex) {
          grouped_ranges[{node.snapshot, node.ancestor}]
              .push_back(RangeEntry{
                  node.leaf, use.changed_child, false, {}});
          continue;
        }
      }
      advance(local, use);
    }
    for (auto &[range_key, entries] : grouped_ranges) {
      const ReplacementSnapshot &range_snapshot =
          arena.snapshots[range_key.first];
      std::sort(entries.begin(), entries.end(),
                [&](const RangeEntry &left, const RangeEntry &right) {
                  return range_snapshot.tin[left.leaf] <
                         range_snapshot.tin[right.leaf];
                });
      const std::size_t group = range_groups.size();
      range_groups.push_back(std::move(entries));
      locals[local].range_batches.push_back(
          RangeBatch{range_key.first, range_key.second, group, 0,
                     range_groups[group].size()});
    }
    std::vector<RangeBatch> pending_ranges =
        std::move(locals[local].range_batches);
    for (const RangeBatch &batch : pending_ranges) {
      expand_range_batch(local, batch);
    }
    std::vector<CommonUse> pending_common =
        std::move(locals[local].common_continuations);
    process_common_uses(local, std::move(pending_common));
    drain_late_work();
  }

  std::vector<bool> needed(locals.size(), false);
  for (std::size_t local = 0; local < locals.size(); ++local) {
    if (locals[local].settled && locals[local].boundary) {
      needed[local] = true;
    }
  }
  for (const OldBoundary &old : old_boundaries) {
    const std::size_t local =
        old.vertex < vertex_count
            ? vertex_to_local[old.vertex]
            : kNoTreeNode;
    if (local != kNoTreeNode && locals[local].settled) {
      needed[local] = true;
    }
  }
  for (std::size_t position = settlement_order.size();
       position-- > 0;) {
    const std::size_t local = settlement_order[position];
    if (!needed[local] || locals[local].fixed) {
      continue;
    }
    if (locals[local].parent == kNoTreeNode) {
      throw std::logic_error(
          "lazy canonical parents do not reach the prefix");
    }
    needed[locals[local].parent] = true;
  }

  std::vector<MaintainedTreeNode> rebuilt;
  rebuilt.reserve(tree.nodes.size());
  std::vector<std::size_t> rebuilt_index(
      locals.size(), kNoTreeNode);
  for (std::size_t index = 0; index < tree.protected_prefix; ++index) {
    MaintainedTreeNode node = tree.nodes[index];
    node.boundary = false;
    rebuilt_index[original_local[index]] = rebuilt.size();
    rebuilt.push_back(node);
  }
  for (const std::size_t local : settlement_order) {
    if (locals[local].fixed || !needed[local]) {
      continue;
    }
    if (locals[local].parent == kNoTreeNode ||
        rebuilt_index[locals[local].parent] == kNoTreeNode) {
      throw std::logic_error(
          "lazy canonical tree is not parent-before-child");
    }
    rebuilt_index[local] = rebuilt.size();
    rebuilt.push_back(MaintainedTreeNode{
        locals[local].vertex, locals[local].distance,
        rebuilt_index[locals[local].parent], locals[local].boundary,
        locals[local].parent_owner, locals[local].parent_role, locals[local].tag});
  }

  enum class BarrierKind : std::uint8_t {
    none,
    threshold,
    discard,
  };
  struct Barrier {
    BarrierKind kind = BarrierKind::none;
    std::size_t boundary_local = kNoTreeNode;
    PathId tail = kEmptyPath;
    std::size_t attach = kNoTreeNode;
  };
  std::vector<Barrier> barriers(tree.nodes.size());
  for (std::size_t child = tree.protected_prefix;
       child < tree.nodes.size(); ++child) {
    const std::size_t old_parent = tree.nodes[child].parent;
    if (barriers[old_parent].kind != BarrierKind::none) {
      barriers[child] = barriers[old_parent];
      continue;
    }
    const std::size_t parent_local =
        original_local[old_parent];
    if (locals[parent_local].settled && locals[parent_local].boundary) {
      barriers[child] = Barrier{
          BarrierKind::threshold, parent_local,
          kEmptyPath, old_parent};
      continue;
    }
    if (!snapshot.parent_changed[child]) {
      continue;
    }
    const EdgeOutcome &edge_outcome = outcome[child];
    if (edge_outcome.kind == EdgeOutcomeKind::threshold) {
      barriers[child] = Barrier{
          BarrierKind::threshold,
          edge_outcome.boundary_local,
          edge_outcome.tail, child};
    } else if (edge_outcome.kind !=
               EdgeOutcomeKind::reached_child) {
      barriers[child].kind = BarrierKind::discard;
    }
  }

  for (OldBoundary &old : old_boundaries) {
    const std::size_t old_local =
        old.vertex < vertex_count
            ? vertex_to_local[old.vertex]
            : kNoTreeNode;
    if (old_local != kNoTreeNode && locals[old_local].settled) {
      const Weight canonical_weight =
          outgoing
              ? checked_weight_add(locals[old_local].distance, owner.delta)
              : checked_weight_sub(locals[old_local].distance, owner.delta);
      const IsolationTag canonical_tag =
          (outgoing ? owner.outgoing_tag_offset
                    : owner.incoming_tag_offset) +
          locals[old_local].tag;
      if (canonical_weight == old.weight &&
          canonical_tag == old.tag) {
#ifdef ALBF_TESTING
        if (preserved_boundary_probe != nullptr) {
          ++*preserved_boundary_probe;
        }
#endif
        old.alive = true;
        continue;
      }
      // A longer branch may reach the endpoint after its canonical path
      // stopped at an earlier threshold.  It cannot replace the shortcut;
      // fall through to the original-path barrier.
    }
    old.alive = false;
    old.replacement_ready = true;
    old.replacement = kInvalidPath;
    if (old_local == kNoTreeNode ||
        locals[old_local].original_node == kNoTreeNode) {
      throw std::logic_error(
          "old boundary left its insertion snapshot");
    }
    const std::size_t leaf = locals[old_local].original_node;
    const Barrier &barrier = barriers[leaf];
    if (barrier.kind != BarrierKind::threshold ||
        barrier.boundary_local >= locals.size() ||
        barrier.attach == kNoTreeNode) {
      continue;
    }

    PathId range = make_range_path(
        arena, snapshot_index, barrier.attach, leaf);
    PathId suffix =
        outgoing
            ? make_concat_path(arena, barrier.tail, range)
            : make_concat_path(arena, range, barrier.tail);
    if (!valid_path(suffix)) {
      continue;
    }
    const Weight boundary_weight = managed_boundary_weight(
        locals[barrier.boundary_local].distance, owner.delta, outgoing,
        "lazy splice produced a negative managed boundary");
    const PathId replacement = managed_boundary_replacement(
        arena, owner, owner_id, outgoing,
        locals[barrier.boundary_local].vertex, boundary_weight,
        locals[barrier.boundary_local].tag, suffix);
    if (!valid_path(replacement) ||
        replacement == kEmptyPath) {
      continue;
    }
    const ReplacementPath &path =
        path_node(arena, replacement);
    const Vertex expected_from =
        outgoing ? owner.steiner : old.vertex;
    const Vertex expected_to =
        outgoing ? old.vertex : owner.steiner;
    if (path.from != expected_from || path.to != expected_to) {
      throw std::logic_error(
          "lazy clipped replacement changed its endpoints");
    }
    if (path.weight != old.weight || path.tag != old.tag) {
      // A lower replacement may intersect a prefix already selected by this
      // owner's canonical tree.  We still follow the suffix to discover the
      // current threshold frontier, but a strictly better prefix does not
      // certify the removed edge's old generation.  Leave its exact key
      // mapped to invalid; higher trees will discard that noncanonical branch.
      continue;
    }
    old.replacement = replacement;
  }

  tree.nodes = std::move(rebuilt);
  for (const Local &entry : locals) {
    vertex_to_local[entry.vertex] = kNoTreeNode;
  }
}

void prune_tree(MaintainedTree &tree, const MaintainedOwner &owner,
                bool outgoing, OwnerId owner_id,
                std::vector<OldBoundary> &old_boundaries,
                std::vector<MaintainedEdge> &edges,
                ReplacementArena &replacements,
                AlmostLinearStats &stats) {
  if (tree.nodes.empty()) {
    return;
  }
  const std::size_t protected_prefix = tree.protected_prefix;
  std::vector<bool> keep(tree.nodes.size(), true);
  std::vector<std::size_t> cut(tree.nodes.size(), kNoTreeNode);
  for (std::size_t index = 0; index < tree.nodes.size(); ++index) {
    tree.nodes[index].boundary = false;
  }

  for (std::size_t index = protected_prefix; index < tree.nodes.size();
       ++index) {
    MaintainedTreeNode &node = tree.nodes[index];
    const std::size_t parent = node.parent;
    if (parent >= index) {
      throw std::logic_error("maintained tree lost parent order");
    }
    if (!keep[parent]) {
      keep[index] = false;
      cut[index] = cut[parent];
      continue;
    }
    if (tree.nodes[parent].boundary) {
      keep[index] = false;
      cut[index] = parent;
      continue;
    }
    const bool crosses =
        outgoing
            ? node.distance >= checked_weight_sub(0, owner.delta)
            : node.distance >= owner.delta;
    if (crosses) {
      node.boundary = true;
    }
  }

  std::map<Vertex, std::size_t> tree_index;
  for (std::size_t index = 0; index < tree.nodes.size(); ++index) {
    const auto [position, inserted] =
        tree_index.emplace(tree.nodes[index].vertex, index);
    if (!inserted) {
      (void)position;
      throw std::logic_error(
          "canonical maintained tree repeats a vertex");
    }
  }

  std::optional<std::size_t> snapshot_index;
  const auto ensure_snapshot = [&]() {
    if (snapshot_index.has_value()) {
      return *snapshot_index;
    }
    snapshot_index =
        make_replacement_snapshot(replacements, tree, outgoing);
    return *snapshot_index;
  };
  const auto register_replacement =
      [&](const ManagedEdgeKey &key, PathId replacement) {
        const auto [position, inserted] =
            replacements.by_edge.emplace(key, replacement);
        if (!inserted) {
          (void)position;
          throw std::logic_error(
              "one managed input edge has two replacement records");
        }
      };

  for (OldBoundary &old : old_boundaries) {
    const ManagedEdgeKey key{
        owner_id, outgoing ? owner.steiner : old.vertex,
        outgoing ? old.vertex : owner.steiner, old.weight, old.tag};
    if (old.replacement_ready) {
      register_replacement(key, old.replacement);
      continue;
    }
    if (!old.alive) {
      register_replacement(key, kInvalidPath);
      continue;
    }
    const auto found = tree_index.find(old.vertex);
    if (found == tree_index.end()) {
      throw std::logic_error(
          "live managed boundary is absent from its canonical tree");
    }
    const std::size_t leaf = found->second;
    std::size_t ancestor = kNoTreeNode;
    if (keep[leaf] && tree.nodes[leaf].boundary) {
      ancestor = leaf;
    } else if (!keep[leaf]) {
      ancestor = cut[leaf];
    }
    if (ancestor == kNoTreeNode || !keep[ancestor] ||
        !tree.nodes[ancestor].boundary) {
      // The old endpoint can remain outside the retained canonical union.
      // Section 4.6 then removes every higher subtree that selected the
      // boundary instead of manufacturing a replacement with no certificate.
      old.alive = false;
      register_replacement(key, kInvalidPath);
      continue;
    }
    const Weight path_weight =
        outgoing
            ? checked_weight_add(tree.nodes[leaf].distance, owner.delta)
            : checked_weight_sub(tree.nodes[leaf].distance, owner.delta);
    if (path_weight < 0) {
      old.alive = false;
      register_replacement(key, kInvalidPath);
      continue;
    }
    if (path_weight != old.weight) {
      throw std::logic_error(
          "canonical replacement did not preserve its weight: "
          "owner=" +
          std::to_string(owner_id) +
          " direction=" + (outgoing ? "out" : "in") +
          " endpoint=" + std::to_string(old.vertex) +
          " old_weight=" + std::to_string(old.weight) +
          " path_weight=" + std::to_string(path_weight) +
          " leaf_distance=" +
          std::to_string(tree.nodes[leaf].distance) +
          " ancestor=" + std::to_string(ancestor) +
          " ancestor_vertex=" +
          std::to_string(tree.nodes[ancestor].vertex));
    }
    if (tree.nodes[ancestor].vertex == old.vertex &&
        path_weight == old.weight) {
      continue;
    }
    const std::size_t replacement_snapshot = ensure_snapshot();
    PathId range = make_range_path(
        replacements, replacement_snapshot, ancestor, leaf);
    const Weight boundary_weight = managed_boundary_weight(
        tree.nodes[ancestor].distance, owner.delta, outgoing,
        "replacement boundary edge became negative");
    const PathId replacement = managed_boundary_replacement(
        replacements, owner, owner_id, outgoing,
        tree.nodes[ancestor].vertex, boundary_weight,
        tree.nodes[ancestor].tag, range);
    if (!valid_path(replacement) ||
        replacement == kEmptyPath) {
      throw std::logic_error(
          "managed boundary lost its replacement path");
    }
    const ReplacementPath &path =
        path_node(replacements, replacement);
    if (path.weight != old.weight || path.tag != old.tag) {
      throw std::logic_error(
          "persistent replacement changed shortcut label");
    }
    register_replacement(key, replacement);
  }

  // A threshold-cut node keeps its boundary flag only if it survived the cut,
  // so clear the flag on cut nodes before asking for the retain mask.
  std::vector<bool> dropped(tree.nodes.size(), false);
  for (std::size_t index = protected_prefix; index < tree.nodes.size();
       ++index) {
    dropped[index] = !keep[index];
  }
  retain_boundary_ancestors(tree, &dropped,
                            &stats.maintenance_tree_nodes_pruned);
  for (const MaintainedTreeNode &leaf : tree.nodes) {
    if (!leaf.boundary) {
      continue;
    }
    const Weight weight = managed_boundary_weight(
        leaf.distance, owner.delta, outgoing,
        "maintained tree boundary became negative");
    const IsolationTag boundary_tag = managed_boundary_tag(
        replacements, owner_id, outgoing, leaf.vertex, weight,
        (outgoing ? owner.outgoing_tag_offset
                  : owner.incoming_tag_offset) +
            leaf.tag);
    edges.push_back(outgoing
                        ? MaintainedEdge{owner.steiner, leaf.vertex, weight,
                                         owner_id, boundary_tag}
                        : MaintainedEdge{leaf.vertex, owner.steiner, weight,
                                         owner_id, boundary_tag});
  }
}

[[nodiscard]] std::vector<OldBoundary>
collect_old_boundaries(const MaintainedTree &tree,
                       const MaintainedOwner &owner, OwnerId owner_id,
                       bool outgoing, ReplacementArena &replacements) {
  std::vector<OldBoundary> result;
  std::map<Vertex, Weight> unique;
  for (const MaintainedTreeNode &node : tree.nodes) {
    if (!node.boundary) {
      continue;
    }
    const Weight weight = managed_boundary_weight(
        node.distance, owner.delta, outgoing,
        "maintained input boundary became negative");
    const auto [position, inserted] =
        unique.emplace(node.vertex, weight);
    if (!inserted) {
      (void)position;
      throw std::logic_error(
          "maintained tree repeats a boundary endpoint");
    }
    const BoundaryIdentity identity{owner_id, outgoing, node.vertex};
    const auto label = replacements.boundary_labels.find(identity);
    if (label == replacements.boundary_labels.end() ||
        !label->second.existed_on_input ||
        label->second.input_weight != weight) {
      throw std::logic_error(
          "maintained tree boundary is absent from the input graph");
    }
    label->second.observed_in_tree = true;
    result.push_back(
        OldBoundary{node.vertex, weight, label->second.input_tag, true});
  }
  return result;
}

[[nodiscard]] WorkGraph
rebuild_managed_boundaries(WorkGraph input, AlmostLinearStats &stats) {
  if (input.owner_count() == 0) {
    return input;
  }
  add_counter(stats.maintenance_rebuilds, 1,
              "maintenance rebuild counter overflow");
  ReplacementArena replacements;
  register_existing_boundary_labels(input, replacements);
  input.remove_managed_boundaries();

  std::vector<MaintainedEdge> rebuilt;
  std::vector<std::size_t> vertex_to_local(
      input.vertex_count(), kNoTreeNode);
  // add_owner requires every referenced lower-level owner to have an earlier
  // ID, so numeric owner order is already a topological maintenance order.
  for (OwnerId owner_id = 0; owner_id < input.owner_count(); ++owner_id) {
    MaintainedOwner &owner = input.owner(owner_id);
    if (owner.delta < 0 ||
        checked_weight_add(owner.anchor_weight, owner.delta) > 0) {
      throw std::logic_error("owner guards no longer clamp its delta");
    }
    std::vector<OldBoundary> old_outgoing =
        collect_old_boundaries(owner.outgoing, owner, owner_id, true,
                               replacements);
    std::vector<OldBoundary> old_incoming =
        collect_old_boundaries(owner.incoming, owner, owner_id, false,
                               replacements);
    splice_tree(owner.outgoing, owner, owner_id, true, old_outgoing,
                replacements, vertex_to_local, stats);
    splice_tree(owner.incoming, owner, owner_id, false, old_incoming,
                replacements, vertex_to_local, stats);
    prune_tree(owner.outgoing, owner, true, owner_id, old_outgoing,
               rebuilt, replacements, stats);
    prune_tree(owner.incoming, owner, false, owner_id, old_incoming,
               rebuilt, replacements, stats);
  }

  for (const auto &[identity, label] : replacements.boundary_labels) {
    (void)identity;
    if (label.existed_on_input && !label.observed_in_tree) {
      throw std::logic_error(
          "managed input edge is absent from its owner's boundary tree");
    }
  }

  std::sort(rebuilt.begin(), rebuilt.end(),
            [](const MaintainedEdge &left, const MaintainedEdge &right) {
              return std::tie(left.from, left.to, left.owner, left.weight,
                              left.tag) <
                     std::tie(right.from, right.to, right.owner, right.weight,
                              right.tag);
            });
  for (std::size_t begin = 0; begin < rebuilt.size();) {
    std::size_t end = begin + 1;
    while (end < rebuilt.size() &&
           rebuilt[end].from == rebuilt[begin].from &&
           rebuilt[end].to == rebuilt[begin].to &&
           rebuilt[end].owner == rebuilt[begin].owner) {
      if (rebuilt[end].weight != rebuilt[begin].weight ||
          rebuilt[end].tag != rebuilt[begin].tag) {
        throw std::logic_error(
            "one managed boundary has inconsistent canonical labels");
      }
      ++end;
    }
    input.add_edge(rebuilt[begin].from, rebuilt[begin].to,
                   rebuilt[begin].weight, EdgeRole::real,
                   rebuilt[begin].owner, rebuilt[begin].tag);
    begin = end;
  }
  return input;
}

[[nodiscard]] std::vector<AnalysisWeight>
vertex_weights(const WorkGraph &graph, const OriginalMeasure &original,
               const Parameters &parameters) {
  const std::size_t n = graph.vertex_count();
  std::vector<std::size_t> base_degree(n, 0);
  for (const WorkEdge &edge : graph.edges()) {
    if (graph.level(edge.from) == 0 && graph.level(edge.to) == 0) {
      ++base_degree[edge.from];
      ++base_degree[edge.to];
    }
  }

  // Scale every lambda value by n. This clears the only denominator in the
  // Section 4.4 formula without changing any smaller-side comparison.
  const AnalysisWeight vertex_scale = std::max<std::size_t>(n, 1);
  const AnalysisWeight h = parameters.h;
  const AnalysisWeight b = parameters.b;
  const AnalysisWeight baseline =
      AnalysisWeight(original.core_edges) * h * b +
      vertex_scale * h * b * b;
  // Observation 4.13 asks for h*b*log^(C+1)(n), where C is the unspecified
  // fixed exponent hidden by Lemma 4.8's tilde-O. The default H(n) eventually
  // dominates log^C(n) for every fixed C, so reuse H as that guard. Unlike a
  // merely per-call n^o(1) guard, its product through O(sqrt(log n)) recursive
  // levels is still 2^O(log^(3/4) n) = n^o(1).
  const AnalysisWeight subpolynomial_guard = h;
  const AnalysisWeight degree_scale =
      vertex_scale * h * b * subpolynomial_guard;

  std::vector<AnalysisWeight> result(n);
  // The degree term above measures arc volume, while the two history terms in
  // the paper range over N^out(v) and N^in(v), i.e. distinct neighbors.
  std::vector<std::uint8_t> counted(n, 0);
  std::vector<std::uint64_t> accrued(n, 0);
  std::vector<Vertex> touched;
  for (Vertex vertex = 0; vertex < n; ++vertex) {
    if (graph.level(vertex) != 0) {
      continue;
    }
    AnalysisWeight value =
        baseline + degree_scale * AnalysisWeight(base_degree[vertex]);
    for (const EdgeId id : graph.outgoing_edges(vertex)) {
      const WorkEdge &edge = graph.edge(id);
      const Vertex neighbor = edge.to;
      if (graph.level(neighbor) != 0) {
        continue;
      }
      const std::uint64_t current = graph.count_backward(neighbor);
      if (edge.backward_history_birth > current) {
        throw std::logic_error(
            "backward history birth exceeds the current counter");
      }
      const std::uint64_t history =
          current - edge.backward_history_birth;
      if (counted[neighbor] == 0) {
        counted[neighbor] = 1;
        accrued[neighbor] = history;
        touched.push_back(neighbor);
      } else {
        accrued[neighbor] = std::max(accrued[neighbor], history);
      }
    }
    for (const Vertex neighbor : touched) {
      value += vertex_scale * AnalysisWeight(accrued[neighbor]);
      counted[neighbor] = 0;
    }
    touched.clear();
    for (const EdgeId id : graph.incoming_edges(vertex)) {
      const WorkEdge &edge = graph.edge(id);
      const Vertex neighbor = edge.from;
      if (graph.level(neighbor) != 0) {
        continue;
      }
      const std::uint64_t current = graph.count_forward(neighbor);
      if (edge.forward_history_birth > current) {
        throw std::logic_error(
            "forward history birth exceeds the current counter");
      }
      const std::uint64_t history =
          current - edge.forward_history_birth;
      if (counted[neighbor] == 0) {
        counted[neighbor] = 1;
        accrued[neighbor] = history;
        touched.push_back(neighbor);
      } else {
        accrued[neighbor] = std::max(accrued[neighbor], history);
      }
    }
    for (const Vertex neighbor : touched) {
      value += vertex_scale * AnalysisWeight(accrued[neighbor]);
      counted[neighbor] = 0;
    }
    touched.clear();
    result[vertex] = value;
  }
  return result;
}

struct RecursiveResult {
  bool negative_cycle = false;
  std::vector<Weight> distance;
  std::vector<bool> finite;
};

[[nodiscard]] std::vector<EdgeId>
sample_negative_edges(const std::vector<EdgeId> &negative_edges,
                      std::size_t branching_factor, std::mt19937_64 &random);

[[nodiscard]] std::optional<std::vector<Weight>>
fixing_potential(const WorkGraph &graph, const std::vector<EdgeId> &sample,
                 const Parameters &parameters, std::mt19937_64 &random,
                 IsolationTagGenerator &tag_generator,
                 AlmostLinearStats &stats, std::size_t depth);

[[nodiscard]] WorkGraph shortcut_round(WorkGraph graph,
                                       const std::vector<EdgeId> &centers,
                                       const OriginalMeasure &original,
                                       const Parameters &parameters,
                                       IsolationTagGenerator &tag_generator,
                                       AlmostLinearStats &stats);

struct ProbedLabels {
  Labels labels;
  bool improved = false;
};

[[nodiscard]] ProbedLabels
bounded_labels_with_probe(const WorkGraph &graph,
                          const std::vector<Seed> &seeds, std::size_t hop_limit,
                          std::size_t probe_vertex_count, EdgeView view,
                          AlmostLinearStats &stats,
                          bool universal_seed_set) {
  if (probe_vertex_count > graph.vertex_count()) {
    throw std::logic_error("hop-probe projection exceeds the graph");
  }
  const std::vector<EdgeId> hops = hop_edges(graph, view);
  ProbedLabels result;
  result.labels = hop_bounded(graph, seeds, hop_limit, view, stats, false,
                              &hops, universal_seed_set);
  Labels probe = result.labels;
  HopCandidates scratch;
  std::vector<Vertex> dirty;
  if (relax_hop_layer(graph, hops, probe, scratch, dirty, stats)) {
    close_nonnegative(graph, probe, view, stats, &dirty);
  }
  for (Vertex vertex = 0; vertex < probe_vertex_count; ++vertex) {
    if (probe.finite[vertex] &&
        (!result.labels.finite[vertex] ||
         probe.distance[vertex] < result.labels.distance[vertex])) {
      result.improved = true;
      break;
    }
  }
  return result;
}

[[nodiscard]] RecursiveResult
finish_recursive(const WorkGraph &graph, const std::vector<Seed> &seeds,
                 std::size_t hop_limit, const std::vector<Weight> &cumulative,
                 std::size_t return_vertex_count, EdgeView view,
                 AlmostLinearStats &stats, bool universal_seed_set) {
  const ProbedLabels probed = bounded_labels_with_probe(
      graph, seeds, hop_limit, return_vertex_count, view, stats,
      universal_seed_set);
  if (probed.improved) {
    return RecursiveResult{true, {}, {}};
  }
  if (return_vertex_count > graph.vertex_count() ||
      cumulative.size() != return_vertex_count) {
    throw std::logic_error("invalid recursive result projection");
  }

  RecursiveResult result;
  result.distance.assign(return_vertex_count, 0);
  result.finite.assign(return_vertex_count, false);
  for (Vertex vertex = 0; vertex < return_vertex_count; ++vertex) {
    if (!probed.labels.finite[vertex]) {
      continue;
    }
    result.finite[vertex] = true;
    result.distance[vertex] =
        checked_weight_add(probed.labels.distance[vertex], cumulative[vertex]);
  }
  return result;
}

[[nodiscard]] RecursiveResult
solve_recursive(WorkGraph graph, std::vector<Seed> seeds,
                const Parameters &parameters, std::mt19937_64 &random,
                IsolationTagGenerator &tag_generator,
                AlmostLinearStats &stats, std::size_t depth,
                bool normalize_input, EdgeView objective_view,
                bool universal_seed_set) {
  add_counter(stats.recursion_calls, 1, "recursion-call counter overflow");
  stats.max_recursion_depth = std::max<std::uint64_t>(
      stats.max_recursion_depth, static_cast<std::uint64_t>(depth));

  const std::size_t return_vertex_count = graph.vertex_count();
  if (normalize_input) {
    graph = normalize(std::move(graph));
  }
  const OriginalMeasure original{
      graph.edge_count(), core_edge_count(graph)};
  add_counter(stats.recursion_tree_input_edges,
              static_cast<std::uint64_t>(original.total_edges),
              "recursion-tree input edge-volume counter overflow");
  add_counter(
      stats.recursion_tree_input_maintenance_nodes,
      static_cast<std::uint64_t>(graph.maintenance_node_count()),
      "recursion-tree maintenance-node counter overflow");
  graph.freeze_negative_hops();
  observe_graph(graph, stats);
  std::vector<Weight> cumulative(return_vertex_count, 0);

  std::vector<EdgeId> negative = actual_negative_edges(graph);
  std::size_t hop_certificate = negative.size();
  for (;;) {
    if (negative.size() <= parameters.base) {
      return finish_recursive(graph, seeds, negative.size(), cumulative,
                              return_vertex_count, objective_view, stats,
                              universal_seed_set);
    }
    if (hop_certificate <= 2) {
      return finish_recursive(graph, seeds, hop_certificate, cumulative,
                              return_vertex_count, objective_view, stats,
                              universal_seed_set);
    }

    const std::vector<EdgeId> sample =
        sample_negative_edges(negative, parameters.b, random);
    const std::optional<std::vector<Weight>> potential =
        fixing_potential(graph, sample, parameters, random, tag_generator,
                         stats, depth);
    if (!potential.has_value()) {
      return RecursiveResult{true, {}, {}};
    }

    apply_potential(graph, *potential);
    if (universal_seed_set) {
      seeds.reserve(return_vertex_count);
      for (Vertex vertex = 0; vertex < return_vertex_count; ++vertex) {
        seeds.push_back(
            Seed{vertex, checked_weight_sub(0, (*potential)[vertex])});
      }
      universal_seed_set = false;
    } else {
      for (Seed &seed : seeds) {
        seed.distance =
            checked_weight_sub(seed.distance, (*potential)[seed.vertex]);
      }
    }
    for (Vertex vertex = 0; vertex < return_vertex_count; ++vertex) {
      cumulative[vertex] =
          checked_weight_add(cumulative[vertex], (*potential)[vertex]);
    }
    // Section 1.1 freezes the negative-hop set for the whole shortcut round:
    // an arc neutralized by this potential is still a hop until the graph is
    // normalized and frozen again below.
    graph = rebuild_managed_boundaries(std::move(graph), stats);
    negative = actual_negative_edges(graph);
    if (negative.empty()) {
      graph.freeze_negative_hops();
      return finish_recursive(graph, seeds, 0, cumulative,
                              return_vertex_count, objective_view, stats,
                              universal_seed_set);
    }
    graph =
        shortcut_round(std::move(graph), negative, original, parameters,
                       tag_generator, stats);
    graph = normalize(std::move(graph));

    graph.freeze_negative_hops();
    observe_graph(graph, stats);
    add_counter(stats.shortcut_rounds, 1,
                "shortcut-round counter overflow");

    const std::size_t reduction = hop_certificate / 3;
    if (reduction == 0) {
      throw std::logic_error("shortcut hop certificate stopped decreasing");
    }
    hop_certificate -= reduction;
    negative = actual_negative_edges(graph);
  }
}

[[nodiscard]] std::uint64_t splitmix64(std::uint64_t value) noexcept {
  value += UINT64_C(0x9e3779b97f4a7c15);
  value = (value ^ (value >> 30U)) * UINT64_C(0xbf58476d1ce4e5b9);
  value = (value ^ (value >> 27U)) * UINT64_C(0x94d049bb133111eb);
  return value ^ (value >> 31U);
}

[[nodiscard]] std::uint64_t uniform_below(std::mt19937_64 &random,
                                          std::uint64_t bound) {
  if (bound == 0) {
    throw std::logic_error("uniform_below requires a positive bound");
  }
  const std::uint64_t threshold = (UINT64_C(0) - bound) % bound;
  for (;;) {
    const std::uint64_t value = random();
    if (value >= threshold) {
      return value % bound;
    }
  }
}

} // namespace

SparseAlmostLinearResult
almost_linear_bellman_ford_sparse(const DirectedGraph &graph, Vertex source,
                                  const AlmostLinearOptions &options) {
  if (source >= graph.vertex_count()) {
    throw std::out_of_range("source vertex is outside the graph");
  }

  std::vector<Vertex> new_to_old;
  std::size_t reachable_edges = 0;
  {
    std::set<Vertex> discovered;
    discovered.insert(source);
    new_to_old.push_back(source);
    for (std::size_t cursor = 0; cursor < new_to_old.size(); ++cursor) {
      const EdgeIdRange outgoing = graph.outgoing_edges(new_to_old[cursor]);
      reachable_edges += outgoing.size();
      for (const EdgeId id : outgoing) {
        const Vertex next = graph.edge(id).to;
        if (discovered.insert(next).second) {
          new_to_old.push_back(next);
        }
      }
    }
  }
  std::sort(new_to_old.begin(), new_to_old.end());
  const auto compact_vertex = [&](Vertex vertex) -> Vertex {
    const auto found =
        std::lower_bound(new_to_old.begin(), new_to_old.end(), vertex);
    if (found == new_to_old.end() || *found != vertex) {
      return new_to_old.size();
    }
    return static_cast<Vertex>(found - new_to_old.begin());
  };

  std::uint64_t seed = options.random_seed;
  if (seed == 0) {
    std::random_device device;
    const std::uint64_t high = device();
    const std::uint64_t low = device();
    seed = (high << 32U) ^ low;
  }
  const Vertex induced_source = compact_vertex(source);
  std::uint64_t isolation_attempt = 0;
  for (;;) {
    SparseAlmostLinearResult output;
    output.stats.peak_vertices = new_to_old.size();
    output.stats.peak_edges = reachable_edges;
    // Choose one schedule from the source-reachable top-level n. The resulting
    // Parameters value is passed unchanged through the entire recursion tree;
    // recursive graph sizes never trigger a family- or size-specific switch.
    const Parameters parameters =
        parameters_for(new_to_old.size(), options, output.stats);
    std::mt19937_64 random(seed);
    const std::uint64_t attempt_domain =
        isolation_attempt * UINT64_C(0x9e3779b97f4a7c15);
    std::mt19937_64 isolation_random(splitmix64(
        seed ^ UINT64_C(0xd1b54a32d192ed03) ^ attempt_domain));
    IsolationTagGenerator tag_generator(isolation_random);

    try {
      WorkGraph work_graph(new_to_old.size());
      work_graph.reserve_edges(reachable_edges);
      for (const Edge &edge : graph.edges()) {
        const Vertex from = compact_vertex(edge.from);
        if (from == new_to_old.size()) {
          continue;
        }
        const Vertex to = compact_vertex(edge.to);
        if (to == new_to_old.size()) {
          throw std::logic_error(
              "an edge from a reachable vertex has an unreachable head");
        }
        work_graph.add_edge(from, to, edge.weight, EdgeRole::real, kNoOwner,
                            tag_generator.next());
      }

      RecursiveResult solved = solve_recursive(
          std::move(work_graph), {{induced_source, 0}}, parameters, random,
          tag_generator, output.stats, 0, true, EdgeView::real_only, false);

      if (solved.negative_cycle) {
        // The theorem reports existence, not the complete downstream -INF
        // closure. Keep Bellman-Ford as a genuinely separate reference
        // instead of hiding O(nm) diagnostic work inside this solver.
        output.sssp.status = SsspStatus::reachable_negative_cycle;
        output.sssp.distance.clear();
        return output;
      }

      output.sssp.status = SsspStatus::success;
      output.sssp.distance.reserve(new_to_old.size());
      if (solved.distance.size() != new_to_old.size() ||
          solved.finite.size() != new_to_old.size()) {
        throw std::logic_error("recursive SSSP result has the wrong size");
      }
      for (Vertex vertex = 0; vertex < new_to_old.size(); ++vertex) {
        if (!solved.finite[vertex]) {
          throw std::logic_error(
              "a source-reachable vertex received an infinite label");
        }
        output.sssp.distance.push_back(
            VertexDistance{new_to_old[vertex], solved.distance[vertex]});
      }
      return output;
    } catch (const IsolationCollision &) {
      // The 192-bit isolation event failed. Discard every statistic from this
      // attempt and replay the same algorithmic random choices with a fresh,
      // deterministically derived isolation stream.
      if (isolation_attempt == std::numeric_limits<std::uint64_t>::max()) {
        throw std::overflow_error("isolation retry counter overflow");
      }
      ++isolation_attempt;
    }
  }
}

AlmostLinearResult
almost_linear_bellman_ford(const DirectedGraph &graph, Vertex source,
                           const AlmostLinearOptions &options) {
  SparseAlmostLinearResult sparse =
      almost_linear_bellman_ford_sparse(graph, source, options);

  AlmostLinearResult output;
  output.stats = sparse.stats;
  output.stats.peak_vertices =
      std::max(output.stats.peak_vertices, graph.vertex_count());
  output.stats.peak_edges =
      std::max(output.stats.peak_edges, graph.edge_count());
  output.sssp.status = sparse.sssp.status;
  if (sparse.sssp.status == SsspStatus::reachable_negative_cycle) {
    return output;
  }

  output.sssp.distance.assign(
      graph.vertex_count(), DistanceLabel{DistanceKind::unreachable, 0});
  for (const VertexDistance &label : sparse.sssp.distance) {
    output.sssp.distance[label.vertex] =
        DistanceLabel{DistanceKind::finite, label.distance};
  }
  return output;
}

namespace {

struct CenterSearch {
  Weight clamped_delta = 0;
  std::vector<Vertex> strong_in;
  std::vector<Vertex> strong_out;
};

struct BoundaryWitness {
  Vertex endpoint = 0;
  Vertex parent = 0;
  Weight distance = 0;
  OwnerId parent_managed_owner = kNoOwner;
  EdgeRole parent_role = EdgeRole::real;
  // The managed shortcut adds its owner's fixed offset to this aggregate path
  // tag. That affine representation makes every later equal-weight
  // cut-and-suffix replacement preserve the full canonical label.
  IsolationTag path_tag;
};

void canonicalize_boundary_witnesses(
    std::vector<BoundaryWitness> &witnesses,
    Vertex protected_root, std::optional<Vertex> protected_target) {
  std::sort(witnesses.begin(), witnesses.end(),
            [](const BoundaryWitness &left, const BoundaryWitness &right) {
              return std::tie(left.endpoint, left.distance, left.path_tag,
                              left.parent,
                              left.parent_managed_owner, left.parent_role) <
                     std::tie(right.endpoint, right.distance, right.path_tag,
                              right.parent,
                              right.parent_managed_owner, right.parent_role);
            });
  std::size_t output = 0;
  for (std::size_t begin = 0; begin < witnesses.size();) {
    std::size_t end = begin + 1;
    while (end < witnesses.size() &&
           witnesses[end].endpoint == witnesses[begin].endpoint) {
      ++end;
    }
    // Section 4.6 keeps the shorter canonical branch when a boundary path
    // intersects a protected root path. Settled search endpoints were already
    // excluded while constructing the boundary. An equal-weight return to a
    // protected endpoint contains a nonempty cycle and therefore has a
    // strictly larger nonnegative isolation tag.
    if (witnesses[begin].endpoint == protected_root ||
        (protected_target.has_value() &&
         witnesses[begin].endpoint == *protected_target)) {
      begin = end;
      continue;
    }
    for (std::size_t position = begin + 1; position < end; ++position) {
      if (witnesses[position].distance ==
              witnesses[position - 1].distance &&
          witnesses[position].path_tag ==
              witnesses[position - 1].path_tag) {
        throw IsolationCollision();
      }
    }
    witnesses[output] = witnesses[begin];
    ++output;
    begin = end;
  }
  witnesses.resize(output);
}

// One insertion tree: the protected root path, then the settled search
// vertices in settlement order, then the boundary leaves. The outgoing tree
// hangs off the center edge (root, negative target) and so protects two
// nodes; the incoming tree is rooted at the center tail and protects one.
[[nodiscard]] MaintainedTree
make_insertion_tree(Vertex root, const std::optional<WorkEdge> &center,
                    const ThresholdSearch &settled,
                    CanonicalSearchWorkspace &workspace,
                    const std::vector<BoundaryWitness> &witnesses) {
  MaintainedTree tree;
  tree.nodes.push_back(MaintainedTreeNode{root, 0, kNoTreeNode, false, kNoOwner,
                                          EdgeRole::real, IsolationTag{}});
  workspace.set_tree_index(root, 0);
  Weight anchor_distance = 0;
  IsolationTag anchor_tag;
  if (center.has_value()) {
    tree.nodes.push_back(MaintainedTreeNode{center->to, center->weight, 0,
                                            false, center->managed_owner,
                                            center->role, center->tag});
    workspace.set_tree_index(center->to, 1);
    anchor_distance = center->weight;
    anchor_tag = center->tag;
  }
  tree.protected_prefix = tree.nodes.size();

  for (const Vertex vertex : settled) {
    if (vertex == root || (center.has_value() && vertex == center->to)) {
      continue;
    }
    tree.nodes.push_back(MaintainedTreeNode{
        vertex,
        checked_weight_add(anchor_distance, workspace.distance(vertex)),
        workspace.tree_index(workspace.parent(vertex)), false,
        workspace.parent_owner(vertex), workspace.parent_role(vertex),
        anchor_tag + workspace.tag(vertex)});
    workspace.set_tree_index(vertex, tree.nodes.size() - 1);
  }
  for (const BoundaryWitness &witness : witnesses) {
    tree.nodes.push_back(MaintainedTreeNode{
        witness.endpoint, witness.distance,
        workspace.tree_index(witness.parent), true,
        witness.parent_managed_owner, witness.parent_role, witness.path_tag});
  }
  retain_boundary_ancestors(tree, nullptr, nullptr);
  return tree;
}

[[nodiscard]] std::vector<CenterSearch>
strong_searches(WorkGraph &graph, const std::vector<EdgeId> &centers,
                const OriginalMeasure &original, const Parameters &parameters,
                AlmostLinearStats &stats);

using ShortcutKey =
    std::tuple<Vertex, Vertex, EdgeRole, bool, OwnerId>;
struct ShortcutValue {
  Weight weight = 0;
  IsolationTag tag;
};
using EdgeMinimum = std::pair<ShortcutKey, ShortcutValue>;
using EdgeMinima = std::vector<EdgeMinimum>;
using ExistingMinimum = std::pair<ShortcutKey, Weight>;
using ExistingMinima = std::vector<ExistingMinimum>;

void minimize_by_key(EdgeMinima &edges) {
  std::stable_sort(
      edges.begin(), edges.end(),
      [](const EdgeMinimum &left, const EdgeMinimum &right) {
        return left.first < right.first;
      });
  std::size_t output = 0;
  for (std::size_t begin = 0; begin < edges.size();) {
    std::size_t end = begin + 1;
    std::size_t best = begin;
    while (end < edges.size() && edges[end].first == edges[begin].first) {
      if (edges[end].second.weight < edges[best].second.weight) {
        best = end;
      }
      ++end;
    }
    edges[output++] = edges[best];
    begin = end;
  }
  edges.resize(output);
}

void record_shortcut(EdgeMinima &pending, const ExistingMinima &existing,
                     Vertex from, Vertex to, Weight weight,
                     const IsolationTag &tag, EdgeRole role,
                     OwnerId managed_owner) {
  const ShortcutKey key{from, to, role, weight < 0, managed_owner};
  const auto old = std::lower_bound(
      existing.begin(), existing.end(), key,
      [](const ExistingMinimum &entry, const ShortcutKey &candidate) {
        return entry.first < candidate;
      });
  if (old != existing.end() && old->first == key) {
    if (old->second <= weight) {
      return;
    }
  }
  pending.emplace_back(key, ShortcutValue{weight, tag});
}

[[nodiscard]] WorkGraph shortcut_round(WorkGraph graph,
                                       const std::vector<EdgeId> &centers,
                                       const OriginalMeasure &original,
                                       const Parameters &parameters,
                                       IsolationTagGenerator &tag_generator,
                                       AlmostLinearStats &stats) {
  if (centers.empty()) {
    return graph;
  }
  const std::vector<CenterSearch> search =
      strong_searches(graph, centers, original, parameters, stats);
  CanonicalSearchWorkspace distance(graph.vertex_count());

  std::vector<EdgeId> negative_out(graph.vertex_count(), kNoEdge);
  std::vector<EdgeId> negative_in(graph.vertex_count(), kNoEdge);
  for (EdgeId id = 0; id < graph.edge_count(); ++id) {
    const WorkEdge &edge = graph.edge(id);
    if (edge.role == EdgeRole::auxiliary || edge.weight >= 0) {
      continue;
    }
    if (negative_out[edge.from] != kNoEdge ||
        negative_in[edge.to] != kNoEdge) {
      throw std::logic_error("negative-edge normalization invariant is broken");
    }
    negative_out[edge.from] = id;
    negative_in[edge.to] = id;
  }

  graph.reserve_vertices(checked_size_add(
      graph.vertex_count(), centers.size(), "shortcut vertex count overflow"));
  graph.reserve_owners(checked_size_add(
      graph.owner_count(), centers.size(), "shortcut owner count overflow"));
  const std::size_t maximum_level = graph.maximum_level();
  if (maximum_level == std::numeric_limits<std::size_t>::max()) {
    throw std::overflow_error("Steiner level overflow");
  }
  const std::size_t new_level = maximum_level + 1;
  std::vector<Vertex> steiner;
  steiner.reserve(centers.size());
  for (std::size_t index = 0; index < centers.size(); ++index) {
    steiner.push_back(graph.add_vertex(new_level));
  }

  ExistingMinima existing;
  existing.reserve(graph.edge_count());
  for (const WorkEdge &edge : graph.edges()) {
    const ShortcutKey key{edge.from, edge.to, edge.role, edge.weight < 0,
                          edge.managed_owner};
    existing.emplace_back(key, edge.weight);
  }
  std::sort(existing.begin(), existing.end());
  existing.erase(
      std::unique(existing.begin(), existing.end(),
                  [](const ExistingMinimum &left,
                     const ExistingMinimum &right) {
                    return left.first == right.first;
                  }),
      existing.end());
  EdgeMinima pending;
  pending.reserve(graph.edge_count());

  for (std::size_t index = 0; index < centers.size(); ++index) {
    EdgeMinima center_pending;
    const WorkEdge &center = graph.edge(centers[index]);
    if (center.weight >= 0) {
      throw std::logic_error("shortcut center is not negative");
    }
    const Weight upper = checked_weight_sub(0, center.weight);
    const Weight delta = search[index].clamped_delta;
    if (delta < 0 || delta > upper) {
      throw std::logic_error("strong-search threshold was not clamped");
    }

    const Weight outward_limit = checked_weight_sub(upper, delta);
    const ThresholdSearch out = threshold_dijkstra(
        graph, center.to, outward_limit, distance, stats);
    for (const Vertex vertex : out) {
      if (!std::binary_search(search[index].strong_out.begin(),
                              search[index].strong_out.end(), vertex)) {
        throw std::logic_error(
            "exact outgoing reach escaped its strong-search certificate");
      }
    }
    std::vector<BoundaryWitness> outgoing_boundary;

    // S2.  The endpoint r' is included even when the strict search is
    // empty; destinations are deduplicated by their minimum witness.
    const auto add_outgoing_boundary =
        [&](Vertex vertex, Weight zero_hop,
            const IsolationTag &zero_hop_tag) {
      const Weight one_hop = checked_weight_add(center.weight, zero_hop);
      const IsolationTag one_hop_tag = center.tag + zero_hop_tag;
      for (const EdgeId id : graph.outgoing_edges(vertex)) {
        const WorkEdge &boundary = graph.edge(id);
        if (boundary.role == EdgeRole::auxiliary || boundary.negative_hop ||
            distance.settled(boundary.to)) {
          continue;
        }
        const Weight tree_distance =
            checked_weight_add(one_hop, boundary.weight);
        const Weight candidate = checked_weight_add(tree_distance, delta);
        if (candidate >= 0) {
          outgoing_boundary.push_back(
              BoundaryWitness{boundary.to, vertex, tree_distance,
                              boundary.managed_owner, boundary.role,
                              one_hop_tag + boundary.tag});
        }
      }
    };
    add_outgoing_boundary(center.to, 0, IsolationTag{});
    for (const Vertex vertex : out) {
      if (vertex != center.to) {
        add_outgoing_boundary(vertex, distance.distance(vertex),
                              distance.tag(vertex));
      }
    }
    canonicalize_boundary_witnesses(
        outgoing_boundary, center.from, center.to);
    MaintainedTree outgoing_tree =
        make_insertion_tree(center.from, center, out, distance,
                            outgoing_boundary);

    // Keep only one destination/weight record per reached negative tail after
    // the outgoing workspace epoch is reused by the incoming search.
    std::vector<std::pair<Vertex, Weight>> outgoing_negative_shortcuts;
    for (const Vertex vertex : out) {
      if (negative_out[vertex] == kNoEdge) {
        continue;
      }
      const WorkEdge &next_negative = graph.edge(negative_out[vertex]);
      const Weight one_hop =
          checked_weight_add(center.weight, distance.distance(vertex));
      outgoing_negative_shortcuts.emplace_back(
          next_negative.to,
          checked_weight_add(one_hop, next_negative.weight));
    }

    const ThresholdSearch in_reverse =
        threshold_dijkstra(graph, center.from, delta, distance, stats, true);
    for (const Vertex vertex : in_reverse) {
      if (!std::binary_search(search[index].strong_in.begin(),
                              search[index].strong_in.end(), vertex)) {
        throw std::logic_error(
            "exact incoming reach escaped its strong-search certificate");
      }
    }
    std::vector<BoundaryWitness> incoming_boundary;

    // S3.  The endpoint r is included even when delta is zero.
    const auto add_incoming_boundary =
        [&](Vertex vertex, Weight zero_hop,
            const IsolationTag &zero_hop_tag) {
      for (const EdgeId id : graph.incoming_edges(vertex)) {
        const WorkEdge &boundary = graph.edge(id);
        if (boundary.role == EdgeRole::auxiliary || boundary.negative_hop ||
            distance.settled(boundary.from)) {
          continue;
        }
        const Weight tree_distance =
            checked_weight_add(boundary.weight, zero_hop);
        const Weight candidate = checked_weight_sub(tree_distance, delta);
        if (candidate >= 0) {
          incoming_boundary.push_back(
              BoundaryWitness{boundary.from, vertex, tree_distance,
                              boundary.managed_owner, boundary.role,
                              boundary.tag + zero_hop_tag});
        }
      }
    };
    add_incoming_boundary(center.from, 0, IsolationTag{});
    for (const Vertex vertex : in_reverse) {
      if (vertex != center.from) {
        add_incoming_boundary(vertex, distance.distance(vertex),
                              distance.tag(vertex));
      }
    }

    canonicalize_boundary_witnesses(
        incoming_boundary, center.from, std::nullopt);
    MaintainedTree incoming_tree =
        make_insertion_tree(center.from, std::nullopt, in_reverse, distance,
                            incoming_boundary);
    if (!outgoing_boundary.empty() || !incoming_boundary.empty()) {
      const IsolationTag incoming_offset = tag_generator.next();
      const IsolationTag outgoing_offset = tag_generator.next();
      const OwnerId owner_id = graph.add_owner(MaintainedOwner{
          new_level, center.from, center.to, steiner[index], center.weight,
          delta, std::move(incoming_tree), std::move(outgoing_tree),
          incoming_offset, outgoing_offset});
      for (const BoundaryWitness &witness : outgoing_boundary) {
        record_shortcut(
            center_pending, existing, steiner[index], witness.endpoint,
            checked_weight_add(witness.distance, delta),
            outgoing_offset + witness.path_tag,
            EdgeRole::real,
            owner_id);
      }
      for (const BoundaryWitness &witness : incoming_boundary) {
        record_shortcut(
            center_pending, existing, witness.endpoint, steiner[index],
            checked_weight_sub(witness.distance, delta),
            incoming_offset + witness.path_tag,
            EdgeRole::real,
            owner_id);
      }
    }

    // S4.
    for (const auto &[to, weight] : outgoing_negative_shortcuts) {
      record_shortcut(center_pending, existing, center.from, to, weight,
                      tag_generator.next(),
                      EdgeRole::real, kNoOwner);
    }

    // S5.
    for (const Vertex vertex : in_reverse) {
      if (negative_in[vertex] == kNoEdge) {
        continue;
      }
      const WorkEdge &previous_negative = graph.edge(negative_in[vertex]);
      const Weight candidate = checked_weight_add(
          checked_weight_add(previous_negative.weight,
                             distance.distance(vertex)),
          center.weight);
      record_shortcut(center_pending, existing, previous_negative.from,
                      center.to, candidate,
                      tag_generator.next(),
                      EdgeRole::real, kNoOwner);
    }

    // S6.  These structural arcs constrain later tilde searches and
    // reweightings, but recursive SSSP explicitly excludes them.
    record_shortcut(center_pending, existing, steiner[index], center.from,
                    delta, tag_generator.next(),
                    EdgeRole::auxiliary, kNoOwner);
    record_shortcut(center_pending, existing, center.to, steiner[index],
                    checked_weight_sub(upper, delta), tag_generator.next(),
                    EdgeRole::auxiliary,
                    kNoOwner);
    if (delta == 0) {
      record_shortcut(center_pending, existing, center.from, steiner[index], 0,
                      tag_generator.next(), EdgeRole::auxiliary, kNoOwner);
    }
    if (delta == upper) {
      record_shortcut(center_pending, existing, steiner[index], center.to, 0,
                      tag_generator.next(), EdgeRole::auxiliary, kNoOwner);
    }
    minimize_by_key(center_pending);
    pending.insert(pending.end(),
                   std::make_move_iterator(center_pending.begin()),
                   std::make_move_iterator(center_pending.end()));
  }

  minimize_by_key(pending);
  graph.reserve_edges(checked_size_add(
      graph.edge_count(), pending.size(), "shortcut edge count overflow"));
  std::uint64_t auxiliary_added = 0;
  for (const auto &[key, value] : pending) {
    const auto [from, to, role, negative, managed_owner] = key;
    (void)negative;
    graph.add_edge(from, to, value.weight, role, managed_owner, value.tag);
    if (role == EdgeRole::auxiliary) {
      ++auxiliary_added;
    }
  }
  add_counter(stats.shortcut_edges_added,
              static_cast<std::uint64_t>(pending.size()),
              "shortcut-edge counter overflow");
  add_counter(stats.auxiliary_shortcut_edges_added, auxiliary_added,
              "auxiliary shortcut-edge counter overflow");
  observe_graph(graph, stats);
  return graph;
}

struct StrongBridge {
  Vertex projected = 0;
  Weight tail_potential = 0;
  Weight weight = 0;
};

struct StrongGraph {
  [[nodiscard]] Vertex incoming_vertex(std::size_t layer,
                                       Vertex vertex) const noexcept {
    return layer * parent_vertices + vertex;
  }

  [[nodiscard]] Vertex outgoing_vertex(std::size_t layer,
                                       Vertex vertex) const noexcept {
    return incoming_end + layer * parent_vertices + vertex;
  }

  [[nodiscard]] Vertex bridge_tail(std::size_t index) const noexcept {
    return layered_end + 2 * index;
  }

  [[nodiscard]] Vertex bridge_head(std::size_t index) const noexcept {
    return bridge_tail(index) + 1;
  }

  [[nodiscard]] bool is_incoming(Vertex vertex) const noexcept {
    return vertex < incoming_end;
  }

  [[nodiscard]] bool is_outgoing(Vertex vertex) const noexcept {
    return vertex >= incoming_end && vertex < layered_end;
  }

  [[nodiscard]] Vertex projected_vertex(Vertex vertex) const {
    if (vertex < layered_end) {
      if (parent_vertices == 0) {
        throw std::logic_error("strong graph has no parent vertices");
      }
      return vertex % parent_vertices;
    }
    const std::size_t index = (vertex - layered_end) / 2;
    if (index >= bridges.size()) {
      throw std::out_of_range("strong vertex is outside the graph");
    }
    return bridges[index].projected;
  }

  WorkGraph graph;
  std::size_t parent_vertices = 0;
  std::size_t incoming_end = 0;
  std::size_t layered_end = 0;
  std::vector<StrongBridge> bridges;
};

// Layer copies of one original vertex usually have the same degree, and hence
// exactly the same lambda' value.  Store those arbitrary-precision values once
// per (original vertex, layered degree) pair instead of making a heap-backed
// big integer for every layered vertex.
struct InternedAnalysisWeights {
  [[nodiscard]] const AnalysisWeight &
  operator[](Vertex vertex) const noexcept {
    return values[index[vertex]];
  }

  [[nodiscard]] std::size_t size() const noexcept { return index.size(); }

  std::vector<AnalysisWeight> values;
  std::vector<std::size_t> index;
};

[[nodiscard]] StrongGraph
build_strong_graph(const WorkGraph &graph, const std::vector<EdgeId> &centers,
                   std::size_t hop_bound, AlmostLinearStats &stats) {
  const std::size_t n = graph.vertex_count();
  const HopTable from_any =
      universal_hop_tables(graph, hop_bound, EdgeView::all, stats);
  const HopTable to_any =
      universal_hop_tables(graph, hop_bound + 1, EdgeView::all, stats, true);

  StrongGraph result;
  // h+1 incoming copies, h+2 outgoing copies. Every copy carries the
  // nonnegative edges; the h+1 outgoing plus h incoming hop transitions and
  // the matching vertical zero arcs account for the rest.
  constexpr const char *kOverflow = "strong instance size overflow";
  const std::size_t layers =
      checked_size_add(checked_size_mul(2, hop_bound, kOverflow), 3, kOverflow);
  const std::size_t incoming_layers =
      checked_size_add(hop_bound, 1, kOverflow);
  const std::size_t transitions = layers - 2;
  std::size_t negative_hops = 0;
  for (const WorkEdge &edge : graph.edges()) {
    if (edge.negative_hop) {
      ++negative_hops;
    }
  }
  result.parent_vertices = n;
  result.incoming_end =
      checked_size_mul(incoming_layers, n, kOverflow);
  result.layered_end = checked_size_mul(layers, n, kOverflow);
  const std::size_t strong_vertices = checked_size_add(
      result.layered_end,
      checked_size_mul(2, centers.size(), kOverflow), kOverflow);
  const std::size_t strong_edges = checked_size_add(
      checked_size_add(
          checked_size_mul(graph.edge_count() - negative_hops, layers,
                           kOverflow),
          checked_size_mul(checked_size_add(negative_hops, n, kOverflow),
                           transitions, kOverflow),
          kOverflow),
      checked_size_mul(3, centers.size(), kOverflow), kOverflow);
  result.graph.reserve_vertices(strong_vertices);
  result.graph.reserve_edges(strong_edges);
  std::vector<Weight> potential;
  potential.reserve(strong_vertices);

  const auto append_vertex = [&](Vertex expected, Weight phi) {
    const Vertex added = result.graph.add_vertex();
    if (added != expected) {
      throw std::logic_error("strong vertex layout changed");
    }
    potential.push_back(phi);
  };

  for (std::size_t layer = 0; layer <= hop_bound; ++layer) {
    for (Vertex vertex = 0; vertex < n; ++vertex) {
      const Labels &reach = from_any.at(hop_bound - layer);
      if (!reach.finite[vertex]) {
        throw std::logic_error("universal incoming hop distance is infinite");
      }
      append_vertex(result.incoming_vertex(layer, vertex),
                    reach.distance[vertex]);
    }
  }
  for (std::size_t layer = 0; layer <= hop_bound + 1; ++layer) {
    for (Vertex vertex = 0; vertex < n; ++vertex) {
      const Labels &reach = to_any.at(hop_bound + 1 - layer);
      if (!reach.finite[vertex]) {
        throw std::logic_error("universal outgoing hop distance is infinite");
      }
      append_vertex(result.outgoing_vertex(layer, vertex),
                    checked_weight_sub(0, reach.distance[vertex]));
    }
  }

  const auto add_reduced_edge = [&](Vertex from, Vertex to, Weight raw_weight,
                                    bool may_be_negative) {
    const Weight reduced =
        reweighted_value(raw_weight, potential[from], potential[to]);
    if (!may_be_negative && reduced < 0) {
      throw std::logic_error(
          "strong layered potential produced a negative arc");
    }
    result.graph.add_edge(from, to, reduced);
  };

  for (std::size_t layer = 0; layer <= hop_bound; ++layer) {
    for (const WorkEdge &edge : graph.edges()) {
      if (!edge.negative_hop) {
        add_reduced_edge(result.incoming_vertex(layer, edge.from),
                         result.incoming_vertex(layer, edge.to), edge.weight,
                         false);
      }
    }
  }
  for (std::size_t layer = 0; layer <= hop_bound + 1; ++layer) {
    for (const WorkEdge &edge : graph.edges()) {
      if (!edge.negative_hop) {
        add_reduced_edge(result.outgoing_vertex(layer, edge.from),
                         result.outgoing_vertex(layer, edge.to), edge.weight,
                         false);
      }
    }
  }

  for (const WorkEdge &edge : graph.edges()) {
    if (!edge.negative_hop) {
      continue;
    }
    for (std::size_t layer = 0; layer <= hop_bound; ++layer) {
      add_reduced_edge(result.outgoing_vertex(layer, edge.from),
                       result.outgoing_vertex(layer + 1, edge.to), edge.weight,
                       false);
    }
    for (std::size_t layer = 0; layer < hop_bound; ++layer) {
      add_reduced_edge(result.incoming_vertex(layer + 1, edge.from),
                       result.incoming_vertex(layer, edge.to), edge.weight,
                       false);
    }
  }
  for (Vertex vertex = 0; vertex < n; ++vertex) {
    for (std::size_t layer = 0; layer <= hop_bound; ++layer) {
      add_reduced_edge(result.outgoing_vertex(layer, vertex),
                       result.outgoing_vertex(layer + 1, vertex), 0, false);
    }
    for (std::size_t layer = 0; layer < hop_bound; ++layer) {
      add_reduced_edge(result.incoming_vertex(layer + 1, vertex),
                       result.incoming_vertex(layer, vertex), 0, false);
    }
  }

  result.bridges.reserve(centers.size());
  for (const EdgeId center_id : centers) {
    const WorkEdge &center = graph.edge(center_id);
    const Weight tail_phi =
        potential[result.incoming_vertex(0, center.from)];
    const Weight head_phi =
        potential[result.outgoing_vertex(0, center.from)];
    const std::size_t index = result.bridges.size();
    const Vertex tail = result.bridge_tail(index);
    const Vertex head = result.bridge_head(index);
    append_vertex(tail, tail_phi);
    append_vertex(head, head_phi);
    add_reduced_edge(result.incoming_vertex(0, center.from), tail, 0, false);
    add_reduced_edge(tail, head, 0, true);
    add_reduced_edge(head, result.outgoing_vertex(0, center.from), 0, false);
    const Weight bridge = reweighted_value(0, tail_phi, head_phi);
    if (bridge >= 0) {
      throw std::logic_error(
          "a negative center did not induce a negative strong bridge");
    }
    result.bridges.push_back(
        StrongBridge{center.from, tail_phi, bridge});
  }
  result.graph.freeze_negative_hops();
  return result;
}

class IncrementalDijkstra {
public:
  IncrementalDijkstra(const WorkGraph &graph, Vertex source,
                      const InternedAnalysisWeights &vertex_weight,
                      EpochDistances &workspace,
                      AlmostLinearStats &stats, bool reverse = false)
      : graph_(graph), vertex_weight_(vertex_weight), workspace_(workspace),
        stats_(stats), reverse_(reverse) {
    if (source >= graph.vertex_count() ||
        vertex_weight.size() != graph.vertex_count()) {
      throw std::logic_error("invalid incremental Dijkstra input");
    }
    workspace_.begin_search();
    workspace_.set_distance(source, 0);
    queue_.emplace(0, source);
  }

  [[nodiscard]] std::optional<HeapEntry> next() {
    discard_stale();
    if (queue_.empty()) {
      return std::nullopt;
    }
    return queue_.top();
  }

  Vertex settle_next() {
    discard_stale();
    if (queue_.empty()) {
      throw std::logic_error("settling an empty Dijkstra frontier");
    }
    const auto [key, vertex] = queue_.top();
    queue_.pop();
    workspace_.mark_settled(vertex);
    settled_vertices_.push_back(vertex);
    processed_weight_ += vertex_weight_[vertex];

    const EdgeIdRange adjacent =
        reverse_ ? graph_.incoming_edges(vertex)
                 : graph_.outgoing_edges(vertex);
    for (const EdgeId id : adjacent) {
      add_counter(stats_.edge_scans, 1, "edge-scan counter overflow");
      const WorkEdge &edge = graph_.edge(id);
      if (edge.negative_hop) {
        continue;
      }
      if (edge.weight < 0) {
        throw std::logic_error(
            "incremental Dijkstra encountered a negative arc");
      }
      const Weight candidate = checked_weight_add(key, edge.weight);
      const Vertex next = reverse_ ? edge.from : edge.to;
      if (workspace_.settled(next)) {
        continue;
      }
      if (!workspace_.seen(next) ||
          candidate < workspace_.distance(next)) {
        workspace_.set_distance(next, candidate);
        queue_.emplace(candidate, next);
      }
    }
    return vertex;
  }

  [[nodiscard]] const AnalysisWeight &processed_weight() const noexcept {
    return processed_weight_;
  }

  [[nodiscard]] const std::vector<Vertex> &settled_vertices() const noexcept {
    return settled_vertices_;
  }

  [[nodiscard]] Weight settled_distance(Vertex vertex) const {
    if (!workspace_.settled(vertex)) {
      throw std::logic_error("requested an unsettled distance");
    }
    return workspace_.distance(vertex);
  }

private:
  void discard_stale() {
    while (!queue_.empty()) {
      const auto [key, vertex] = queue_.top();
      if (!workspace_.settled(vertex) && workspace_.seen(vertex) &&
          key == workspace_.distance(vertex)) {
        return;
      }
      queue_.pop();
    }
  }

  const WorkGraph &graph_;
  const InternedAnalysisWeights &vertex_weight_;
  EpochDistances &workspace_;
  AlmostLinearStats &stats_;
  bool reverse_ = false;
  std::vector<Vertex> settled_vertices_;
  std::priority_queue<HeapEntry, std::vector<HeapEntry>,
                      std::greater<HeapEntry>>
      queue_;
  AnalysisWeight processed_weight_ = 0;
};

[[nodiscard]] bool sum_reaches(Weight left, Weight right, Weight threshold) {
  if (left < 0 || right < 0 || threshold < 0) {
    throw std::logic_error("strong-search keys must be nonnegative");
  }
  return left >= threshold || right >= threshold - left;
}

[[nodiscard]] CenterSearch
paired_strong_search(const WorkEdge &center, const StrongGraph &strong,
                     std::size_t center_index,
                     const InternedAnalysisWeights &prime_weight,
                     EpochDistances &incoming_workspace,
                     EpochDistances &outgoing_workspace,
                     AlmostLinearStats &stats) {
  if (center_index >= strong.bridges.size()) {
    throw std::out_of_range("strong-search center is outside the graph");
  }
  const StrongBridge &bridge_meta = strong.bridges[center_index];
  IncrementalDijkstra incoming(strong.graph, strong.bridge_tail(center_index),
                               prime_weight, incoming_workspace, stats, true);
  IncrementalDijkstra outgoing(strong.graph, strong.bridge_head(center_index),
                               prime_weight, outgoing_workspace, stats);

  const Weight bridge = bridge_meta.weight;
  const Weight threshold = checked_weight_sub(0, bridge);
  bool infinite_incoming = false;
  Weight delta_tail = 0;
  AnalysisWeight outgoing_choice;
  AnalysisWeight incoming_choice;

  for (;;) {
    const std::optional<HeapEntry> next_in = incoming.next();
    const std::optional<HeapEntry> next_out = outgoing.next();
    if (!next_in.has_value()) {
      infinite_incoming = true;
      break;
    }
    if (!next_out.has_value() ||
        sum_reaches(next_in->first, next_out->first, threshold)) {
      delta_tail = next_in->first;
      break;
    }

    AnalysisWeight::add_into(outgoing.processed_weight(),
                             prime_weight[next_out->second], outgoing_choice);
    AnalysisWeight::add_into(incoming.processed_weight(),
                             prime_weight[next_in->second], incoming_choice);
    if (outgoing_choice <= incoming_choice) {
      outgoing.settle_next();
    } else {
      incoming.settle_next();
    }
  }

  const Weight upper = checked_weight_sub(0, center.weight);
  Weight delta = upper;
  if (!infinite_incoming) {
    const Weight projected =
        checked_weight_add(delta_tail, bridge_meta.tail_potential);
    delta = std::min(upper, std::max<Weight>(0, projected));
  }

  CenterSearch result;
  result.clamped_delta = delta;
  std::vector<Vertex> projected_in;
  std::vector<Vertex> projected_out;

  Weight outgoing_threshold = 0;
  if (!infinite_incoming) {
    outgoing_threshold = checked_weight_sub(threshold, delta_tail);
  }
  for (const Vertex vertex : incoming.settled_vertices()) {
    if (strong.is_incoming(vertex) &&
        (infinite_incoming || incoming.settled_distance(vertex) < delta_tail)) {
      projected_in.push_back(strong.projected_vertex(vertex));
    }
  }
  for (const Vertex vertex : outgoing.settled_vertices()) {
    if (strong.is_outgoing(vertex) &&
        !infinite_incoming &&
        outgoing.settled_distance(vertex) < outgoing_threshold) {
      projected_out.push_back(strong.projected_vertex(vertex));
    }
  }
  std::sort(projected_in.begin(), projected_in.end());
  projected_in.erase(std::unique(projected_in.begin(), projected_in.end()),
                     projected_in.end());
  std::sort(projected_out.begin(), projected_out.end());
  projected_out.erase(std::unique(projected_out.begin(), projected_out.end()),
                      projected_out.end());
  result.strong_in = std::move(projected_in);
  result.strong_out = std::move(projected_out);
  return result;
}

[[nodiscard]] std::vector<CenterSearch>
strong_searches(WorkGraph &graph, const std::vector<EdgeId> &centers,
                const OriginalMeasure &original, const Parameters &parameters,
                AlmostLinearStats &stats) {
  if (centers.empty()) {
    return {};
  }
  const std::vector<AnalysisWeight> lambda =
      vertex_weights(graph, original, parameters);
  const std::size_t strong_h =
      effective_hop_bound(graph, parameters.h);
  StrongGraph strong =
      build_strong_graph(graph, centers, strong_h, stats);
  observe_graph(strong.graph, stats);

  AnalysisWeight original_weight = 0;
  for (const AnalysisWeight &weight : lambda) {
    original_weight += weight;
  }
  const std::size_t copied_layers =
      checked_size_add(checked_size_mul(2, strong_h,
                                        "strong layer count overflow"),
                       3, "strong layer count overflow");
  AnalysisWeight total_weight =
      AnalysisWeight(copied_layers) * original_weight;
  for (const EdgeId center_id : centers) {
    total_weight +=
        AnalysisWeight(2) * lambda[graph.edge(center_id).from];
  }
  // The paper uses lambda'(v) = lambda(v) + deg(v) Lambda / (2m).
  // Multiplying every lambda' by 2m clears that denominator exactly.
  const AnalysisWeight twice_edges =
      2 * AnalysisWeight(std::max<std::size_t>(strong.graph.edge_count(), 1));
  InternedAnalysisWeights prime_weight;
  prime_weight.index.resize(strong.graph.vertex_count());
  prime_weight.values.reserve(lambda.size());
  std::vector<std::vector<std::pair<std::size_t, std::size_t>>>
      value_by_degree(lambda.size());
  for (Vertex vertex = 0; vertex < strong.graph.vertex_count(); ++vertex) {
    const Vertex projected = strong.projected_vertex(vertex);
    const std::size_t degree = strong.graph.outgoing_edges(vertex).size() +
                               strong.graph.incoming_edges(vertex).size();
    auto &variants = value_by_degree[projected];
    const auto found = std::find_if(
        variants.begin(), variants.end(),
        [&](const auto &entry) { return entry.first == degree; });
    if (found != variants.end()) {
      prime_weight.index[vertex] = found->second;
      continue;
    }
    const std::size_t value_index = prime_weight.values.size();
    prime_weight.values.push_back(twice_edges * lambda[projected] +
                                  AnalysisWeight(degree) * total_weight);
    variants.emplace_back(degree, value_index);
    prime_weight.index[vertex] = value_index;
  }

  std::vector<CenterSearch> searches;
  searches.reserve(centers.size());
  EpochDistances incoming_workspace(strong.graph.vertex_count());
  EpochDistances outgoing_workspace(strong.graph.vertex_count());
  for (std::size_t index = 0; index < centers.size(); ++index) {
    CenterSearch current = paired_strong_search(
        graph.edge(centers[index]), strong, index, prime_weight,
        incoming_workspace, outgoing_workspace, stats);
    for (const Vertex vertex : current.strong_out) {
      if (graph.level(vertex) == 0) {
        graph.increment_forward(vertex);
      }
    }
    for (const Vertex vertex : current.strong_in) {
      if (graph.level(vertex) == 0) {
        graph.increment_backward(vertex);
      }
    }
    searches.push_back(std::move(current));
  }
  return searches;
}

// Validated algebraic layout of a fixing product. A terminal child reads it
// directly; a nonterminal child materializes exactly the same IDs and order.
struct FixingProductLayout {
  const WorkGraph &parent;
  const std::vector<EdgeId> &sample;
  std::size_t hop_bound = 0;
  std::size_t parent_vertices = 0;
  std::size_t copy_count = 0;
  std::size_t copied_vertices = 0;
  std::size_t logical_vertices = 0;
  std::size_t logical_edges = 0;
  std::size_t logical_maintenance_nodes = 0;
  Weight large = 0;
  Weight bridge_weight = 0;
  std::vector<EdgeId> frozen_edges;
  std::vector<Vertex> level_zero_vertices;

  FixingProductLayout(const WorkGraph &input,
                      const std::vector<EdgeId> &sample_edges,
                      std::size_t bound)
      : parent(input), sample(sample_edges), hop_bound(bound),
        parent_vertices(input.vertex_count()) {
    if (hop_bound == 0) {
      throw std::logic_error("fixing instance needs a positive hop bound");
    }
    if (hop_bound > (std::numeric_limits<std::size_t>::max() - 1) / 2) {
      throw std::overflow_error("fixing layer count overflow");
    }

    constexpr const char *kOverflow = "fixing instance size overflow";
    copy_count = 2 * hop_bound + 1;
    copied_vertices =
        checked_size_mul(copy_count, parent_vertices, kOverflow);

    Weight maximum_magnitude = 0;
    frozen_edges.reserve(parent.edge_count());
    for (EdgeId id = 0; id < parent.edge_count(); ++id) {
      const WorkEdge &edge = parent.edge(id);
      if (edge.negative_hop != (edge.weight < 0)) {
        throw std::logic_error(
            "fixing instance was built after hop signs changed");
      }
      if (!edge.negative_hop) {
        continue;
      }
      frozen_edges.push_back(id);
      maximum_magnitude =
          std::max(maximum_magnitude, checked_weight_sub(0, edge.weight));
    }
    for (Vertex vertex = 0; vertex < parent_vertices; ++vertex) {
      if (parent.level(vertex) == 0) {
        level_zero_vertices.push_back(vertex);
      }
    }

    logical_vertices = checked_size_add(
        copied_vertices, checked_size_mul(2, sample.size(), kOverflow),
        kOverflow);
    logical_edges = checked_size_add(
        checked_size_add(
            checked_size_mul(copy_count, parent.edge_count(), kOverflow),
            checked_size_mul(
                checked_size_mul(2, hop_bound, kOverflow),
                checked_size_add(frozen_edges.size(),
                                 level_zero_vertices.size(), kOverflow),
                kOverflow),
            kOverflow),
        checked_size_mul(3, sample.size(), kOverflow), kOverflow);
    logical_maintenance_nodes = checked_size_mul(
        copy_count, parent.maintenance_node_count(), kOverflow);

    large = checked_weight_add(maximum_magnitude, 1);
    for (const WorkEdge &edge : parent.edges()) {
      if (edge.negative_hop) {
        static_cast<void>(checked_weight_add(large, edge.weight));
      }
    }
    const Weight two_h =
        checked_weight_mul(2, static_cast<Weight>(hop_bound));
    bridge_weight =
        checked_weight_sub(0, checked_weight_mul(two_h, large));

    for (std::size_t index = 0; index < sample.size(); ++index) {
      const WorkEdge &center = parent.edge(sample[index]);
      if (!center.negative_hop) {
        throw std::logic_error("fixing sample is not a frozen negative edge");
      }
    }
  }
};

// The materialized builder assigns fresh tags to every transition, vertical
// arc, and bridge.  The base-case computation never reads those tags, but
// later parent work observes the generator state.  Consume the identical
// sequence, including random_nonzero retries, without storing the tags.
void consume_fixing_leaf_tags(const FixingProductLayout &layout,
                              IsolationTagGenerator &tag_generator) {
  const std::size_t copied_edges = checked_size_mul(
      layout.copy_count, layout.parent.edge_count(),
      "fixing copied-edge count overflow");
  const std::size_t generated_edges = layout.logical_edges - copied_edges;
  for (std::size_t index = 0; index < generated_edges; ++index) {
    static_cast<void>(tag_generator.next());
  }
}

void close_fixing_copy(const FixingProductLayout &layout,
                       std::vector<Weight> &distance,
                       AlmostLinearStats &stats) {
  if (distance.size() != layout.parent_vertices) {
    throw std::logic_error("implicit fixing layer has the wrong size");
  }
  std::priority_queue<HeapEntry, std::vector<HeapEntry>,
                      std::greater<HeapEntry>>
      queue;
  for (Vertex vertex = 0; vertex < layout.parent_vertices; ++vertex) {
    if (distance[vertex] < 0) {
      queue.emplace(distance[vertex], vertex);
    }
  }

  while (!queue.empty()) {
    const auto [key, vertex] = queue.top();
    queue.pop();
    if (key != distance[vertex]) {
      continue;
    }
    for (const EdgeId id : layout.parent.outgoing_edges(vertex)) {
      add_counter(stats.edge_scans, 1, "edge-scan counter overflow");
      const WorkEdge &edge = layout.parent.edge(id);
      if (edge.negative_hop) {
        continue;
      }
      if (edge.weight < 0) {
        throw std::logic_error(
            "implicit fixing closure encountered a negative arc");
      }
      const Weight candidate = checked_weight_add(key, edge.weight);
      if (candidate < distance[edge.to]) {
        distance[edge.to] = candidate;
        queue.emplace(candidate, edge.to);
      }
    }
  }
}

void advance_fixing_copy_chain(const FixingProductLayout &layout,
                               const std::vector<Weight> &current,
                               std::vector<Weight> &next,
                               AlmostLinearStats &stats) {
  if (current.size() != layout.parent_vertices) {
    throw std::logic_error("implicit fixing layer has the wrong size");
  }
  next.assign(layout.parent_vertices, 0);
  for (const EdgeId id : layout.frozen_edges) {
    add_counter(stats.edge_scans, 1, "edge-scan counter overflow");
    const WorkEdge &edge = layout.parent.edge(id);
    if (current[edge.from] >= 0) {
      continue;
    }
    const Weight transition = checked_weight_add(layout.large, edge.weight);
    const Weight candidate =
        checked_weight_add(current[edge.from], transition);
    if (candidate < next[edge.to]) {
      next[edge.to] = candidate;
    }
  }
  for (const Vertex vertex : layout.level_zero_vertices) {
    add_counter(stats.edge_scans, 1, "edge-scan counter overflow");
    if (current[vertex] >= 0) {
      continue;
    }
    const Weight candidate =
        checked_weight_add(current[vertex], layout.large);
    if (candidate < next[vertex]) {
      next[vertex] = candidate;
    }
  }
  close_fixing_copy(layout, next, stats);
}

struct FixingLeafState {
  std::vector<Weight> head;
  std::vector<Weight> tail;
  std::vector<Weight> base;
  std::vector<Weight> current;
  std::vector<Weight> next;
};

void close_fixing_product(const FixingProductLayout &layout,
                          FixingLeafState &state,
                          AlmostLinearStats &stats) {
  state.current.assign(layout.parent_vertices, 0);
  for (std::size_t index = 0; index < layout.sample.size(); ++index) {
    if (state.head[index] >= 0) {
      continue;
    }
    // The bridge head's zero arc enters the last backward copy.
    add_counter(stats.edge_scans, 1, "edge-scan counter overflow");
    const Vertex root = layout.parent.edge(layout.sample[index]).from;
    state.current[root] = std::min(state.current[root], state.head[index]);
  }
  close_fixing_copy(layout, state.current, stats);

  // b_h -> ... -> b_1 -> base copy.
  for (std::size_t layer = 0; layer < layout.hop_bound; ++layer) {
    advance_fixing_copy_chain(layout, state.current, state.next, stats);
    state.current.swap(state.next);
  }
  state.base = state.current;

  // base copy -> f_1 -> ... -> f_h.
  for (std::size_t layer = 0; layer < layout.hop_bound; ++layer) {
    advance_fixing_copy_chain(layout, state.current, state.next, stats);
    state.current.swap(state.next);
  }
  for (std::size_t index = 0; index < layout.sample.size(); ++index) {
    const Vertex root = layout.parent.edge(layout.sample[index]).from;
    state.tail[index] = state.current[root];
    if (state.tail[index] < 0) {
      // f_h(root)->tail is zero; settling tail then scans and skips the
      // frozen-negative middle bridge.
      add_counter(stats.edge_scans, 2, "edge-scan counter overflow");
    }
  }
}

bool advance_fixing_leaf(const FixingProductLayout &layout,
                         FixingLeafState &state,
                         AlmostLinearStats &stats) {
  add_counter(stats.edge_scans,
              static_cast<std::uint64_t>(layout.sample.size()),
              "edge-scan counter overflow");
  bool changed = false;
  for (std::size_t index = 0; index < layout.sample.size(); ++index) {
    const Weight candidate =
        checked_weight_add(state.tail[index], layout.bridge_weight);
    if (candidate < state.head[index]) {
      state.head[index] = candidate;
      changed = true;
    }
  }
  if (!changed) {
    return false;
  }
  close_fixing_product(layout, state, stats);
  return true;
}

void observe_fixing_leaf(const FixingProductLayout &layout,
                         AlmostLinearStats &stats) {
  stats.peak_vertices =
      std::max(stats.peak_vertices, layout.logical_vertices);
  stats.peak_edges = std::max(stats.peak_edges, layout.logical_edges);
  stats.peak_maintenance_tree_nodes = std::max(
      stats.peak_maintenance_tree_nodes, layout.logical_maintenance_nodes);
}

[[nodiscard]] std::optional<std::vector<Weight>>
implicit_fixing_leaf_potential(const WorkGraph &graph,
                               const std::vector<EdgeId> &sample,
                               std::size_t hop_bound,
                               IsolationTagGenerator &tag_generator,
                               AlmostLinearStats &stats,
                               std::size_t child_depth) {
  const FixingProductLayout layout(graph, sample, hop_bound);
  consume_fixing_leaf_tags(layout, tag_generator);

  // This is the same recursive node that solve_recursive would enter after
  // materialization. Report its logical input volume and peak, not its small
  // physical product descriptor.
  observe_fixing_leaf(layout, stats);
  add_counter(stats.recursion_calls, 1, "recursion-call counter overflow");
  stats.max_recursion_depth = std::max<std::uint64_t>(
      stats.max_recursion_depth, static_cast<std::uint64_t>(child_depth));
  add_counter(stats.recursion_tree_input_edges,
              static_cast<std::uint64_t>(layout.logical_edges),
              "recursion-tree input edge-volume counter overflow");
  add_counter(stats.recursion_tree_input_maintenance_nodes,
              static_cast<std::uint64_t>(
                  layout.logical_maintenance_nodes),
              "recursion-tree maintenance-node counter overflow");
  add_counter(stats.uniform_initial_closures_skipped, 1,
              "uniform-closure skip counter overflow");

  FixingLeafState state;
  state.head.assign(sample.size(), 0);
  state.tail.assign(sample.size(), 0);
  state.base.assign(graph.vertex_count(), 0);
  for (std::size_t layer = 0;
       layer < sample.size() &&
       advance_fixing_leaf(layout, state, stats);
       ++layer) {
  }

  // The explicit child probes one further real negative hop over its entire
  // vertex set. Any successful advance therefore witnesses the same
  // improvement; the closure is executed inside advance before reporting it.
  if (advance_fixing_leaf(layout, state, stats)) {
    return std::nullopt;
  }
  return state.base;
}

[[nodiscard]] WorkGraph
build_fixing_instance(const WorkGraph &graph, const std::vector<EdgeId> &sample,
                      std::size_t hop_bound,
                      IsolationTagGenerator &tag_generator) {
  const FixingProductLayout layout(graph, sample, hop_bound);
  const std::size_t n = layout.parent_vertices;
  const std::size_t copy_count = layout.copy_count;
  WorkGraph result;
  constexpr const char *kOverflow = "fixing instance size overflow";
  result.reserve_vertices(layout.logical_vertices);
  result.reserve_edges(layout.logical_edges);
  const std::size_t owner_count = graph.owner_count();
  result.reserve_owners(
      checked_size_mul(copy_count, owner_count, kOverflow));
  const auto copy_vertex = [n](std::size_t copy, Vertex vertex) -> Vertex {
    return copy * n + vertex;
  };
  const auto copy_owner = [owner_count](std::size_t copy,
                                        OwnerId owner) -> OwnerId {
    return copy * owner_count + owner;
  };
  for (std::size_t copy = 0; copy < copy_count; ++copy) {
    for (Vertex vertex = 0; vertex < n; ++vertex) {
      const Vertex expected = copy_vertex(copy, vertex);
      if (result.add_vertex(
          graph.level(vertex), graph.count_forward(vertex),
          graph.count_backward(vertex)) != expected) {
        throw std::logic_error("fixing vertex layout changed");
      }
    }
  }

  for (std::size_t copy = 0; copy < copy_count; ++copy) {
    for (OwnerId owner_id = 0; owner_id < owner_count; ++owner_id) {
      const MaintainedOwner &owner = graph.owner(owner_id);
      const auto remap_tree = [&](const MaintainedTree &tree,
                                  bool outgoing) {
        MaintainedTree mapped = tree;
        for (std::size_t index = 0; index < mapped.nodes.size(); ++index) {
          MaintainedTreeNode &node = mapped.nodes[index];
          if (node.vertex >= n) {
            throw std::logic_error(
                "fixing tree vertex is outside its parent graph");
          }
          node.vertex = copy_vertex(copy, node.vertex);
          if (node.parent_managed_owner != kNoOwner) {
            if (node.parent_managed_owner >= owner_id) {
              throw std::logic_error(
                  "recursive tree references an unmapped owner");
            }
            node.parent_managed_owner =
                copy_owner(copy, node.parent_managed_owner);
          }
          if (index != 0 &&
              physical_tree_arc(tree, index, outgoing).weight < 0) {
            node.parent_role = EdgeRole::auxiliary;
          }
        }
        return mapped;
      };
      if (owner.root >= n || owner.negative_target >= n ||
          owner.steiner >= n) {
        throw std::logic_error(
            "fixing owner vertex is outside its parent graph");
      }
      const OwnerId expected = copy_owner(copy, owner_id);
      if (result.add_owner(MaintainedOwner{
              owner.level, copy_vertex(copy, owner.root),
              copy_vertex(copy, owner.negative_target),
              copy_vertex(copy, owner.steiner), owner.anchor_weight,
              owner.delta, remap_tree(owner.incoming, false),
              remap_tree(owner.outgoing, true), owner.incoming_tag_offset,
              owner.outgoing_tag_offset}) != expected) {
        throw std::logic_error("fixing owner layout changed");
      }
    }
  }

  const auto forward_copy = [&](std::size_t layer) -> std::size_t {
    if (layer == 0 || layer > hop_bound) {
      throw std::logic_error("invalid forward fixing layer");
    }
    return layer;
  };
  const auto backward_copy = [&](std::size_t layer) -> std::size_t {
    if (layer == 0 || layer > hop_bound) {
      throw std::logic_error("invalid backward fixing layer");
    }
    return hop_bound + layer;
  };

  for (std::size_t copy = 0; copy < copy_count; ++copy) {
    for (const WorkEdge &edge : graph.edges()) {
      // G+ makes exactly the frozen negative arcs E_fake in this recursive
      // instance. Every nonnegative edge of G, including a parent E_fake
      // edge, is a real constraint here. Thus the recursive SSSP excludes its
      // own E_fake while its distances are still a valid potential for every
      // edge that was nonnegative in the parent round.
      const EdgeRole copied_role =
          edge.negative_hop ? EdgeRole::auxiliary : EdgeRole::real;
      if (edge.managed_owner != kNoOwner &&
          edge.managed_owner >= owner_count) {
        throw std::logic_error(
            "fixing edge references an unmapped owner");
      }
      const OwnerId copied_owner =
          edge.managed_owner == kNoOwner
              ? kNoOwner
              : copy_owner(copy, edge.managed_owner);
      result.add_edge(copy_vertex(copy, edge.from),
                      copy_vertex(copy, edge.to), edge.weight, copied_role,
                      copied_owner, edge.tag,
                      CoreHistoryBirth{edge.forward_history_birth,
                                       edge.backward_history_birth});
    }
  }

  for (const EdgeId edge_id : layout.frozen_edges) {
    const WorkEdge &edge = graph.edge(edge_id);
    const Weight transition = checked_weight_add(layout.large, edge.weight);
    result.add_edge(copy_vertex(0, edge.from),
                    copy_vertex(forward_copy(1), edge.to), transition,
                    EdgeRole::real, kNoOwner, tag_generator.next());
    for (std::size_t layer = 1; layer < hop_bound; ++layer) {
      result.add_edge(copy_vertex(forward_copy(layer), edge.from),
                      copy_vertex(forward_copy(layer + 1), edge.to),
                      transition, EdgeRole::real, kNoOwner,
                      tag_generator.next());
    }
    for (std::size_t layer = 1; layer < hop_bound; ++layer) {
      result.add_edge(copy_vertex(backward_copy(layer + 1), edge.from),
                      copy_vertex(backward_copy(layer), edge.to), transition,
                      EdgeRole::real, kNoOwner, tag_generator.next());
    }
    result.add_edge(copy_vertex(backward_copy(1), edge.from),
                    copy_vertex(0, edge.to), transition, EdgeRole::real,
                    kNoOwner, tag_generator.next());
  }

  for (const Vertex vertex : layout.level_zero_vertices) {
    result.add_edge(copy_vertex(0, vertex),
                    copy_vertex(forward_copy(1), vertex), layout.large,
                    EdgeRole::real, kNoOwner, tag_generator.next());
    for (std::size_t layer = 1; layer < hop_bound; ++layer) {
      result.add_edge(copy_vertex(forward_copy(layer), vertex),
                      copy_vertex(forward_copy(layer + 1), vertex),
                      layout.large, EdgeRole::real, kNoOwner,
                      tag_generator.next());
    }
    for (std::size_t layer = 1; layer < hop_bound; ++layer) {
      result.add_edge(copy_vertex(backward_copy(layer + 1), vertex),
                      copy_vertex(backward_copy(layer), vertex), layout.large,
                      EdgeRole::real, kNoOwner, tag_generator.next());
    }
    result.add_edge(copy_vertex(backward_copy(1), vertex),
                    copy_vertex(0, vertex), layout.large, EdgeRole::real,
                    kNoOwner, tag_generator.next());
  }

  std::size_t bridge_index = 0;
  for (const EdgeId edge_id : sample) {
    const WorkEdge &center = graph.edge(edge_id);
    const Vertex expected_tail = layout.copied_vertices + 2 * bridge_index;
    const Vertex tail = result.add_vertex();
    const Vertex head = result.add_vertex();
    if (tail != expected_tail || head != expected_tail + 1) {
      throw std::logic_error("fixing bridge layout changed");
    }
    result.add_edge(copy_vertex(forward_copy(hop_bound), center.from), tail, 0,
                    EdgeRole::real, kNoOwner, tag_generator.next());
    result.add_edge(tail, head, layout.bridge_weight,
                    EdgeRole::real, kNoOwner, tag_generator.next());
    result.add_edge(head,
                    copy_vertex(backward_copy(hop_bound), center.from), 0,
                    EdgeRole::real, kNoOwner, tag_generator.next());
    ++bridge_index;
  }
  if (result.vertex_count() != layout.logical_vertices ||
      result.edge_count() != layout.logical_edges ||
      result.owner_count() != copy_count * owner_count) {
    throw std::logic_error("fixing instance size formula is inconsistent");
  }
  return result;
}

[[nodiscard]] std::vector<EdgeId>
sample_negative_edges(const std::vector<EdgeId> &negative_edges,
                      std::size_t branching_factor, std::mt19937_64 &random) {
  static_assert(sizeof(std::size_t) <= sizeof(std::uint64_t),
                "sampling requires size_t to fit in uint64_t");
  if (negative_edges.size() <= 1) {
    return {};
  }
  const std::size_t quotient = negative_edges.size() / branching_factor;
  const std::size_t remainder = negative_edges.size() % branching_factor;
  const std::size_t remainder_twice_ceil =
      remainder == 0 ? 0 : (remainder <= branching_factor - remainder ? 1 : 2);
  const std::size_t maximum_sample =
      std::min(negative_edges.size() - 1,
               std::max<std::size_t>(1, 2 * quotient + remainder_twice_ceil));
  for (;;) {
    std::vector<EdgeId> sample;
    for (const EdgeId id : negative_edges) {
      if (uniform_below(random, static_cast<std::uint64_t>(branching_factor)) ==
          0) {
        sample.push_back(id);
      }
    }
    // Chernoff rejection makes the reduction in the recursive negative-edge
    // parameter deterministic: every child has at most ceil(2k/b) real
    // negative edges. Empty samples remain legal.
    if (sample.size() <= maximum_sample) {
      return sample;
    }
  }
}

[[nodiscard]] std::optional<std::vector<Weight>>
fixing_potential(const WorkGraph &graph, const std::vector<EdgeId> &sample,
                 const Parameters &parameters, std::mt19937_64 &random,
                 IsolationTagGenerator &tag_generator,
                 AlmostLinearStats &stats, std::size_t depth) {
  if (sample.empty()) {
    return std::vector<Weight>(graph.vertex_count(), 0);
  }

  // The strong search is asymmetric (h incoming and h+1 outgoing), so the
  // fixing graph uses the larger side.
  const std::size_t clamped_h = effective_hop_bound(graph, parameters.h);
  const std::size_t fixing_h =
      clamped_h == std::numeric_limits<std::size_t>::max()
          ? throw std::overflow_error("fixing hop bound overflow")
          : clamped_h + 1;
  if (sample.size() <= parameters.base) {
    return implicit_fixing_leaf_potential(
        graph, sample, fixing_h, tag_generator, stats, depth + 1);
  }

  WorkGraph instance =
      build_fixing_instance(graph, sample, fixing_h, tag_generator);
  observe_graph(instance, stats);

  RecursiveResult child = solve_recursive(
      std::move(instance), {}, parameters, random, tag_generator, stats,
      depth + 1, false, EdgeView::real_only, true);
  if (child.negative_cycle) {
    return std::nullopt;
  }

  std::vector<Weight> potential(graph.vertex_count(), 0);
  for (Vertex vertex = 0; vertex < graph.vertex_count(); ++vertex) {
    // Copy zero is the fixing graph's vertex prefix, so its IDs are identical
    // to the parent IDs and remain stable if recursion appends vertices.
    if (vertex >= child.finite.size() || !child.finite[vertex]) {
      throw std::logic_error(
          "universal recursive source returned an infinite label");
    }
    potential[vertex] = child.distance[vertex];
  }
  return potential;
}

} // namespace

#ifdef ALBF_TESTING
std::uint64_t count_preserved_boundaries_for_testing(
    const DirectedGraph &graph, Vertex source,
    const AlmostLinearOptions &options) {
  if (preserved_boundary_probe != nullptr) {
    throw std::logic_error("managed-boundary test probes cannot be nested");
  }
  std::uint64_t count = 0;
  struct ResetProbe {
    ~ResetProbe() { preserved_boundary_probe = nullptr; }
  } reset;
  preserved_boundary_probe = &count;
  static_cast<void>(
      almost_linear_bellman_ford_sparse(graph, source, options));
  return count;
}

void verify_directional_history_birth_transfer_for_testing() {
  WorkGraph graph;
  constexpr std::uint64_t kTailForwardCount = 11;
  constexpr std::uint64_t kFirstHeadBackwardCount = 13;
  constexpr std::uint64_t kSecondHeadBackwardCount = 17;
  const Vertex tail = graph.add_vertex(0, kTailForwardCount, 0);
  const Vertex first_head =
      graph.add_vertex(0, 0, kFirstHeadBackwardCount);
  const Vertex second_head =
      graph.add_vertex(0, 0, kSecondHeadBackwardCount);
  const EdgeId first = graph.add_edge(
      tail, first_head, -7, EdgeRole::real, kNoOwner, {},
      CoreHistoryBirth{2, 3});
  const EdgeId second = graph.add_edge(
      tail, second_head, -5, EdgeRole::real, kNoOwner, {},
      CoreHistoryBirth{5, 7});

  const auto history_mass = [](const WorkGraph &candidate) {
    using Pair = std::pair<Vertex, Vertex>;
    std::map<Pair, std::pair<std::uint64_t, std::uint64_t>> accrued;
    for (const WorkEdge &edge : candidate.edges()) {
      const std::uint64_t forward = candidate.count_forward(edge.from);
      const std::uint64_t backward = candidate.count_backward(edge.to);
      if (edge.forward_history_birth > forward ||
          edge.backward_history_birth > backward) {
        throw std::logic_error(
            "history-transfer fixture produced a future birth");
      }
      auto &pair = accrued[Pair{edge.from, edge.to}];
      pair.first =
          std::max(pair.first, forward - edge.forward_history_birth);
      pair.second =
          std::max(pair.second, backward - edge.backward_history_birth);
    }
    std::uint64_t mass = 0;
    for (const auto &[endpoints, history] : accrued) {
      (void)endpoints;
      add_counter(mass, history.first,
                  "history-transfer fixture overflow");
      add_counter(mass, history.second,
                  "history-transfer fixture overflow");
    }
    return mass;
  };
  const std::uint64_t old_history_mass = history_mass(graph);

  WorkGraph normalized = normalize(std::move(graph));
  if (normalized.vertex_count() != 5 || normalized.edge_count() != 4) {
    throw std::logic_error(
        "history-transfer fixture was not normalized as one group");
  }
  const Vertex entry = 3;
  const Vertex exit = 4;
  const WorkEdge &first_residual = normalized.edge(first);
  const WorkEdge &second_residual = normalized.edge(second);
  const WorkEdge &prefix = normalized.edge(2);
  const WorkEdge &center = normalized.edge(3);

  if (prefix.from != tail || prefix.to != entry ||
      prefix.forward_history_birth != 2 ||
      prefix.backward_history_birth != 0) {
    throw std::logic_error(
        "normalization did not transfer the earliest first-arc birth");
  }
  if (center.from != entry || center.to != exit ||
      center.forward_history_birth != 0 ||
      center.backward_history_birth != 0) {
    throw std::logic_error(
        "normalization gave its synthetic center inherited history");
  }
  if (first_residual.from != exit || first_residual.to != first_head ||
      first_residual.forward_history_birth != 0 ||
      first_residual.backward_history_birth != 3 ||
      second_residual.from != exit ||
      second_residual.to != second_head ||
      second_residual.forward_history_birth != 0 ||
      second_residual.backward_history_birth != 7) {
    throw std::logic_error(
        "normalization did not transfer the last-arc births");
  }
  if (history_mass(normalized) > old_history_mass) {
    throw std::logic_error(
        "one-role normalization duplicated directional history");
  }

  // History is deduplicated by endpoint rather than role. Splitting a real
  // and an auxiliary parallel into role-specific prefixes/residuals can
  // therefore expose two copies of one old endpoint-pair contribution, but
  // never more than the two-role constant congestion.
  WorkGraph cross_role;
  const Vertex cross_tail =
      cross_role.add_vertex(0, kTailForwardCount, 0);
  const Vertex cross_head =
      cross_role.add_vertex(0, 0, kFirstHeadBackwardCount);
  cross_role.add_edge(cross_tail, cross_head, -7, EdgeRole::real,
                      kNoOwner, {}, CoreHistoryBirth{2, 3});
  cross_role.add_edge(cross_tail, cross_head, -5, EdgeRole::auxiliary,
                      kNoOwner, {}, CoreHistoryBirth{2, 3});
  const std::uint64_t cross_role_old_mass = history_mass(cross_role);
  WorkGraph cross_role_normalized = normalize(std::move(cross_role));
  if (history_mass(cross_role_normalized) != 2 * cross_role_old_mass) {
    throw std::logic_error(
        "cross-role normalization lost its constant-congestion bound");
  }
}

void verify_noncanonical_lazy_splice_for_testing() {
  constexpr OwnerId kFirstLowerOwner = 0;
  constexpr OwnerId kSecondLowerOwner = 1;
  constexpr OwnerId kOwner = 2;
  constexpr Vertex kRoot = 0;
  constexpr Vertex kAnchor = 1;
  constexpr Vertex kFirstParent = 2;
  constexpr Vertex kFirstBoundary = 3;
  constexpr Vertex kSecondParent = 4;
  constexpr Vertex kSecondBoundary = 5;
  constexpr Vertex kIntersection = 6;
  constexpr Vertex kBeforeThreshold = 7;
  constexpr Vertex kThreshold = 8;
  constexpr Vertex kSteiner = 9;

  std::mt19937_64 random(UINT64_C(0x6e6f6e63616e6f6e));
  IsolationTagGenerator tags(random);
  const IsolationTag anchor_arc_tag = tags.next();
  const IsolationTag first_parent_arc_tag = tags.next();
  const IsolationTag second_parent_arc_tag = tags.next();
  const IsolationTag first_to_intersection_tag = tags.next();
  const IsolationTag intersection_to_first_tag = tags.next();
  const IsolationTag second_to_intersection_tag = tags.next();
  const IsolationTag intersection_to_before_tag = tags.next();
  const IsolationTag before_to_threshold_tag = tags.next();
  const IsolationTag threshold_to_second_tag = tags.next();
  const IsolationTag outgoing_offset = tags.next();

  const IsolationTag first_parent_tag =
      anchor_arc_tag + first_parent_arc_tag;
  const IsolationTag first_boundary_tag =
      first_parent_tag + first_to_intersection_tag +
      intersection_to_first_tag;
  const IsolationTag second_parent_tag =
      anchor_arc_tag + second_parent_arc_tag;
  const IsolationTag second_boundary_tag =
      second_parent_tag + second_to_intersection_tag +
      intersection_to_before_tag + before_to_threshold_tag +
      threshold_to_second_tag;

  MaintainedTree tree;
  tree.nodes = {
      MaintainedTreeNode{kRoot, 0, kNoTreeNode, false, kNoOwner,
                         EdgeRole::real, {}},
      MaintainedTreeNode{kAnchor, -10, 0, false, kNoOwner,
                         EdgeRole::real, anchor_arc_tag},
      MaintainedTreeNode{kFirstParent, -9, 1, false, kNoOwner,
                         EdgeRole::real, first_parent_tag},
      MaintainedTreeNode{kFirstBoundary, 0, 2, true, kFirstLowerOwner,
                         EdgeRole::real, first_boundary_tag},
      MaintainedTreeNode{kSecondParent, -8, 1, false, kNoOwner,
                         EdgeRole::real, second_parent_tag},
      MaintainedTreeNode{kSecondBoundary, 0, 4, true, kSecondLowerOwner,
                         EdgeRole::real, second_boundary_tag},
  };
  tree.protected_prefix = 2;

  ReplacementArena arena;
  const PathId first_prefix = make_arc_path(
      arena,
      PhysicalTreeArc{kFirstParent, kIntersection, 2, kFirstLowerOwner,
                      EdgeRole::real, first_to_intersection_tag});
  const PathId first_suffix = make_arc_path(
      arena,
      PhysicalTreeArc{kIntersection, kFirstBoundary, 7, kNoOwner,
                      EdgeRole::real, intersection_to_first_tag});
  const PathId first_replacement =
      make_concat_path(arena, first_prefix, first_suffix);

  PathId second_replacement = make_arc_path(
      arena,
      PhysicalTreeArc{kSecondParent, kIntersection, 2, kSecondLowerOwner,
                      EdgeRole::real, second_to_intersection_tag});
  second_replacement = make_concat_path(
      arena, second_replacement,
      make_arc_path(
          arena,
          PhysicalTreeArc{kIntersection, kBeforeThreshold, 4, kNoOwner,
                          EdgeRole::real, intersection_to_before_tag}));
  second_replacement = make_concat_path(
      arena, second_replacement,
      make_arc_path(
          arena,
          PhysicalTreeArc{kBeforeThreshold, kThreshold, 1, kNoOwner,
                          EdgeRole::real, before_to_threshold_tag}));
  second_replacement = make_concat_path(
      arena, second_replacement,
      make_arc_path(
          arena,
          PhysicalTreeArc{kThreshold, kSecondBoundary, 1, kNoOwner,
                          EdgeRole::real, threshold_to_second_tag}));

  const PhysicalTreeArc first_old =
      physical_tree_arc(tree, 3, true);
  const PhysicalTreeArc second_old =
      physical_tree_arc(tree, 5, true);
  arena.by_edge.emplace(
      ManagedEdgeKey{kFirstLowerOwner, first_old.from, first_old.to,
                     first_old.weight, first_old.tag},
      first_replacement);
  arena.by_edge.emplace(
      ManagedEdgeKey{kSecondLowerOwner, second_old.from, second_old.to,
                     second_old.weight, second_old.tag},
      second_replacement);

  MaintainedOwner owner;
  owner.level = 3;
  owner.root = kRoot;
  owner.negative_target = kAnchor;
  owner.steiner = kSteiner;
  owner.anchor_weight = -10;
  owner.delta = 2;
  owner.outgoing_tag_offset = outgoing_offset;

  std::vector<OldBoundary> old_boundaries{
      OldBoundary{kFirstBoundary, 2,
                  outgoing_offset + first_boundary_tag, true, false,
                  kInvalidPath},
      OldBoundary{kSecondBoundary, 2,
                  outgoing_offset + second_boundary_tag, true, false,
                  kInvalidPath},
  };
  std::vector<std::size_t> vertex_to_local(kSteiner + 1, kNoTreeNode);
  AlmostLinearStats stats;
  splice_tree(tree, owner, kOwner, true, old_boundaries, arena,
              vertex_to_local, stats);

  if (!old_boundaries[0].alive ||
      old_boundaries[0].replacement_ready) {
    throw std::logic_error(
        "exact lazy replacement did not preserve its boundary generation");
  }
  if (old_boundaries[1].alive ||
      !old_boundaries[1].replacement_ready ||
      old_boundaries[1].replacement != kInvalidPath) {
    throw std::logic_error(
        "noncanonical lazy replacement was not discarded");
  }
  const auto threshold_generation = arena.boundary_labels.find(
      BoundaryIdentity{kOwner, true, kThreshold});
  if (threshold_generation == arena.boundary_labels.end() ||
      !threshold_generation->second.rebuilt_weight.has_value() ||
      *threshold_generation->second.rebuilt_weight != 0) {
    throw std::logic_error(
        "noncanonical splice did not construct its new threshold generation");
  }
}

void verify_implicit_fixing_leaf_for_testing(
    const DirectedGraph &graph, const std::vector<EdgeId> &sample,
    std::size_t hop_bound, std::size_t base_negative_vertices,
    std::uint64_t seed) {
  if (sample.empty() || sample.size() > base_negative_vertices) {
    throw std::invalid_argument(
        "fixing-leaf differential requires a nonempty base-case sample");
  }

  std::mt19937_64 explicit_isolation(splitmix64(seed));
  std::mt19937_64 implicit_isolation(splitmix64(seed));
  IsolationTagGenerator explicit_tags(explicit_isolation);
  IsolationTagGenerator implicit_tags(implicit_isolation);
  const auto make_parent = [&](IsolationTagGenerator &tags) {
    WorkGraph parent;
    for (Vertex vertex = 0; vertex < graph.vertex_count(); ++vertex) {
      parent.add_vertex(vertex + 1 == graph.vertex_count() ? 1 : 0);
    }
    if (graph.vertex_count() >= 4) {
      MaintainedTree incoming;
      incoming.nodes.push_back(
          MaintainedTreeNode{0, 0, kNoTreeNode, false, kNoOwner,
                             EdgeRole::real, {}});
      incoming.protected_prefix = 1;
      MaintainedTree outgoing;
      outgoing.nodes.push_back(
          MaintainedTreeNode{0, 0, kNoTreeNode, false, kNoOwner,
                             EdgeRole::real, {}});
      outgoing.nodes.push_back(
          MaintainedTreeNode{1, 1, 0, false, kNoOwner, EdgeRole::real, {}});
      outgoing.protected_prefix = 2;
      const Vertex steiner = graph.vertex_count() - 1;
      const OwnerId owner = parent.add_owner(MaintainedOwner{
          1, 0, 1, steiner, 0, 0, std::move(incoming),
          std::move(outgoing), {}, {}});
      for (const Edge &edge : graph.edges()) {
        parent.add_edge(edge.from, edge.to, edge.weight, EdgeRole::real,
                        kNoOwner, tags.next());
      }
      parent.add_edge(0, steiner, 1, EdgeRole::real, owner, tags.next());
      parent.add_edge(steiner, 1, 1, EdgeRole::real, owner, tags.next());
      parent.add_edge(2, 0, 2, EdgeRole::auxiliary, kNoOwner, tags.next());
      parent.add_edge(2, 0, -1, EdgeRole::auxiliary, kNoOwner, tags.next());
    } else {
      for (const Edge &edge : graph.edges()) {
        parent.add_edge(edge.from, edge.to, edge.weight, EdgeRole::real,
                        kNoOwner, tags.next());
      }
    }
    parent.freeze_negative_hops();
    return parent;
  };
  WorkGraph explicit_parent = make_parent(explicit_tags);
  WorkGraph implicit_parent = make_parent(implicit_tags);

  Parameters parameters;
  parameters.b = 2;
  parameters.h = hop_bound;
  parameters.base = base_negative_vertices;
  AlmostLinearStats explicit_stats;
  AlmostLinearStats implicit_stats;
  std::mt19937_64 explicit_random(seed ^ UINT64_C(0x4f1bbcdc676f9d2d));
  std::mt19937_64 implicit_random(seed ^ UINT64_C(0x4f1bbcdc676f9d2d));

  WorkGraph instance = build_fixing_instance(
      explicit_parent, sample, hop_bound, explicit_tags);
  observe_graph(instance, explicit_stats);
  RecursiveResult child = solve_recursive(
      std::move(instance), {}, parameters, explicit_random, explicit_tags,
      explicit_stats, 1, false, EdgeView::real_only, true);
  std::optional<std::vector<Weight>> explicit_potential;
  if (!child.negative_cycle) {
    std::vector<Weight> values(graph.vertex_count(), 0);
    for (Vertex vertex = 0; vertex < graph.vertex_count(); ++vertex) {
      if (vertex >= child.finite.size() || !child.finite[vertex]) {
        throw std::logic_error(
            "explicit fixing leaf returned an infinite base-copy label");
      }
      values[vertex] = child.distance[vertex];
    }
    explicit_potential = std::move(values);
  }

  const std::optional<std::vector<Weight>> implicit_potential =
      implicit_fixing_leaf_potential(
          implicit_parent, sample, hop_bound, implicit_tags, implicit_stats, 1);
  if (explicit_potential != implicit_potential) {
    throw std::logic_error(
        "implicit fixing leaf disagrees with the explicit product");
  }

  const auto same_logical_stats = [](const AlmostLinearStats &left,
                                     const AlmostLinearStats &right) {
    return left.recursion_calls == right.recursion_calls &&
           left.max_recursion_depth == right.max_recursion_depth &&
           left.shortcut_rounds == right.shortcut_rounds &&
           left.peak_vertices == right.peak_vertices &&
           left.peak_edges == right.peak_edges &&
           left.peak_maintenance_tree_nodes ==
               right.peak_maintenance_tree_nodes &&
           left.shortcut_edges_added == right.shortcut_edges_added &&
           left.auxiliary_shortcut_edges_added ==
               right.auxiliary_shortcut_edges_added &&
           left.recursion_tree_input_edges ==
               right.recursion_tree_input_edges &&
           left.recursion_tree_input_maintenance_nodes ==
               right.recursion_tree_input_maintenance_nodes &&
           left.maintenance_rebuilds == right.maintenance_rebuilds &&
           left.maintenance_tree_nodes_pruned ==
               right.maintenance_tree_nodes_pruned &&
           left.maintenance_tree_arc_splices ==
               right.maintenance_tree_arc_splices &&
           left.uniform_initial_closures_skipped ==
               right.uniform_initial_closures_skipped;
  };
  if (!same_logical_stats(explicit_stats, implicit_stats)) {
    throw std::logic_error(
        "implicit fixing leaf reports different logical statistics");
  }
  if (explicit_tags.next() != implicit_tags.next()) {
    throw std::logic_error(
        "implicit fixing leaf changed the isolation-tag stream");
  }
  if (explicit_isolation != implicit_isolation) {
    throw std::logic_error(
        "implicit fixing leaf changed the isolation random state");
  }
  if (explicit_random != implicit_random) {
    throw std::logic_error(
        "implicit fixing leaf changed the algorithmic random stream");
  }
}
#endif

} // namespace albf
