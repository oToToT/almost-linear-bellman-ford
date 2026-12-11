#pragma once

#include <algorithm>
#include <cassert>
#include <cstddef>
#include <functional>
#include <limits>
#include <queue>
#include <stdexcept>
#include <utility>
#include <vector>

namespace mikan::detail {

// Monotone integer keys in [0, max_key]. Bucket zero holds the current
// minimum. Other buckets are ordered by the most significant differing
// digit and its value. Equal-key records may be extracted in any order.
class BallRadixQueue {
public:
  using Entry = std::pair<std::size_t, std::size_t>;

  explicit BallRadixQueue(std::size_t max_key) {
    unsigned width = 0;
    for (auto value = max_key; value; value >>= 1) ++width;
    if (width >= std::numeric_limits<std::size_t>::digits)
      throw std::length_error("ball radix table exceeds the address space");
    while (digit_bits_ * digit_bits_ < width) ++digit_bits_;
    base_ = std::size_t{1} << digit_bits_;
    levels_.resize(std::size_t{1} << width);
    for (std::size_t key = 1; key < levels_.size(); ++key)
      levels_[key] = 1 + levels_[key >> digit_bits_];
    heads_.assign(1 + base_ * ((width + digit_bits_ - 1) / digit_bits_), empty_slot);
  }

  bool empty() const { return heads_[0] == empty_slot && occupied_.empty(); }

  void push(Entry entry) {
    assert(entry.first >= last_ && entry.first < levels_.size());
    auto slot = free_head_;
    if (slot == empty_slot) {
      slot = nodes_.size();
      nodes_.push_back({entry, empty_slot});
    } else {
      free_head_ = nodes_[slot].next;
      nodes_[slot].entry = entry;
    }
    link(slot);
  }

  Entry pop() {
    assert(!empty());
    if (heads_[0] == empty_slot) {
      const auto bucket = occupied_.top();
      occupied_.pop();
      auto slot = heads_[bucket];
      heads_[bucket] = empty_slot;
      last_ = nodes_[slot].entry.first;
      for (auto i = nodes_[slot].next; i != empty_slot; i = nodes_[i].next)
        last_ = std::min(last_, nodes_[i].entry.first);
      // Every record in this bucket moves down at least one digit level.
      while (slot != empty_slot) {
        const auto next = nodes_[slot].next;
        link(slot);
        slot = next;
      }
    }
    const auto slot = heads_[0];
    heads_[0] = nodes_[slot].next;
    nodes_[slot].next = free_head_;
    free_head_ = slot;
    return nodes_[slot].entry;
  }

  // A budget can expire with many live records. Clear only occupied buckets
  // and keep the node capacity for the next direction, center or scale.
  void clear() {
    while (!occupied_.empty()) {
      heads_[occupied_.top()] = empty_slot;
      occupied_.pop();
    }
    heads_[0] = empty_slot;
    last_ = 0;
    free_head_ = empty_slot;
    nodes_.clear();
  }

private:
  static constexpr auto empty_slot = std::numeric_limits<std::size_t>::max();
  struct Node { Entry entry; std::size_t next; };
  std::vector<Node> nodes_;
  std::vector<std::size_t> heads_;
  std::priority_queue<std::size_t, std::vector<std::size_t>, std::greater<>> occupied_;
  std::vector<unsigned char> levels_;
  std::size_t last_ = 0, free_head_ = empty_slot, base_;
  unsigned digit_bits_ = 1;

  void link(std::size_t slot) {
    const auto key = nodes_[slot].entry.first;
    std::size_t bucket = 0;
    if (key != last_) {
      const unsigned digit = levels_[key ^ last_] - 1;
      bucket = 1 + digit * base_ + ((key >> (digit_bits_ * digit)) & (base_ - 1));
      if (heads_[bucket] == empty_slot) occupied_.push(bucket);
    }
    nodes_[slot].next = heads_[bucket];
    heads_[bucket] = slot;
  }
};

} // namespace mikan::detail
