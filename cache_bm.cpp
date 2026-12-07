// Darst–Reichman–Biroli §II; alternate native/common/bm.hpp:47–81,101–123.
// This includes the original fixed-L implementation. No sampler code is substituted.
#include "bm.hpp"
#include <array>
#include <iostream>

namespace {
using Tags = std::array<uint16_t, bm::N>;
using Cells = std::array<uint8_t, bm::N>;

// Lossless sparse encoding: every missing index has value zero, not “unobserved”.
template<class A> void sparse(const A& values) {
  bool first = true;
  for (int i = 0; i < bm::N; ++i) if (values[i]) {
    if (!first) std::cout << ',';
    std::cout << i << ':' << +values[i];
    first = false;
  }
}
void snapshot(const char* name, int mode, int a, int b, int outcome, const Tags& t, const Cells& c) {
  std::cout << name << '\t' << mode << '\t' << a << '\t' << b << '\t' << outcome << '\t';
  sparse(t); std::cout << '\t'; sparse(c); std::cout << '\n';
}
}

int main() {
  constexpr int P = 10;
  constexpr int positions[P] = {0,1,75,105,135,165,555,777,1080,1800};
  Tags tags{};
  for (int k = 0; k < P; ++k) tags[positions[k]] = k+1;
  Tags replay = tags;
  Cells cells{}, rebuilt{};
  bm::unpack(P, tags.data(), cells.data());
  snapshot("initial", 0, 0, 0, -2, tags, cells);

  struct Row { const char* name; int mode, a, b, expected; };
  const Row script[] = {
    {"redraw-vacancies",0,1000,1001,-1}, {"redraw-source",1,51,50,-1},
    {"redraw-like-tags",0,75,105,-1}, {"reject-local-occupied",1,0,1,0},
    {"reject-illegal",0,75,14,0}, {"exchange",0,0,75,1},
    {"hop-x-seam",1,0,14,1}, {"hop-common",0,14,12,1},
    {"reverse-oriented-far",0,900,12,1}, {"hop-z-seam",1,1,3151,1},
    {"exchange-after-hops",0,900,555,1}, {"hop-y-seam",1,900,1110,1}
  };
  for (const auto& r : script) {
    const bm::Pair pair{r.a, r.b};
    int out = -1;
    if (bm::eligible(cells.data(), pair, r.mode)) {
      out = bm::allowed(cells.data(), pair, r.mode);
      if (out) bm::apply(cells.data(), tags.data(), pair);
    }
    // Separate oracle: only replay the scripted mathematical swaps. Re-run the
    // validating initializer on all 3375 tags after *every* step, including holds.
    if (r.expected == 1) std::swap(replay[r.a], replay[r.b]);
    bm::unpack(P, replay.data(), rebuilt.data());
    if (out != r.expected || replay != tags || rebuilt != cells)
      throw std::runtime_error(std::string("BM discrepancy: ") + r.name);
    snapshot(r.name, r.mode, r.a, r.b, out, tags, cells);
  }
}
