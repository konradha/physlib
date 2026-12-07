// One actual ABI sweep. Reconstruct only the proposed endpoint stream by its absolute cursor;
// do not recompute the CPU's decisions or choose the stopping point in this exporter.
#include "bm.h"
#include "common/bm.hpp"
#include <array>
#include <iostream>
#include <memory>
#include <stdexcept>

int main(int argc, char **argv) {
  if (argc != 2 || (std::string(argv[1]) != "0" && std::string(argv[1]) != "1")) return 2;
  int mode = argv[1][0] - '0';
  constexpr uint32_t id = 31;
  constexpr uint64_t seed = 193, start = 471, previous = 29;
  constexpr int p = 10;
  std::array<uint16_t,bm::N> tags{};
  auto showTags = [&]() {
    for (size_t i = 0; i < tags.size(); ++i) std::cout << (i ? " " : "") << tags[i];
    std::cout << '\n';
  };
  // Place the line along the first local candidate: its source and target are
  // occupied, so that candidate MUST spend budget without advancing acceptance.
  auto first = bm::candidate(seed,id,start,1);
  int dir = 0;
  while (dir < 6 && bm::neighbor(first.a, dir) != first.b) ++dir;
  if (dir == 6) throw std::runtime_error("local candidate is not a neighbor");
  for (int i = 0, at = first.a; i < p; ++i, at = bm::neighbor(at,dir)) tags[at] = uint16_t(i+1);
  showTags();
  uint64_t raw = start, accepted = previous;
  std::unique_ptr<void,decltype(&bm_close)> h(bm_open(1,p,seed,&id,mode,tags.data(),&raw,&accepted),bm_close);
  if (!h || bm_step(h.get(),1) || bm_read(h.get(),tags.data(),&raw,&accepted))
    throw std::runtime_error(bm_error());
  if (mode == 1 && accepted-previous >= p) throw std::runtime_error("expected a counted rejection");
  showTags();
  std::cout << mode << ' ' << raw-start << ' ' << accepted-previous << '\n';
  // Include one *real* subsequent proposal: it must be left unread, even if it is ineligible.
  for (uint64_t cursor = start; cursor <= raw; ++cursor) {
    auto pair = bm::candidate(seed,id,cursor,mode);
    std::cout << pair.a << ' ' << pair.b << '\n';
  }
}
