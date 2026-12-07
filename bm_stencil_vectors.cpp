// Darst–Reichman–Biroli §II. Extract small periodic stars with the unchanged
// size-parametric primitive and ask the unmodified fixed-L=15 unpacker to judge
// each star. This is not a small-side run of the alternate sampler.
#include "common/bm.hpp"
#include <array>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <string_view>

namespace {
constexpr int particles = 10;
static_assert(bm::L == 15);

// Center is flat site 0. Distinct signed leaves of a 15-torus are nonadjacent;
// each occupied leaf has degree at most one, regardless of its tag's species.
bool native_star(int center_species, unsigned occupied) {
  std::array<uint16_t, bm::N> labels{};
  std::array<uint8_t, bm::N> cells;
  constexpr int representative[] = {0, 1, 2, 7};
  const int center_tag = representative[center_species];
  labels[0] = center_tag;
  int tag = 1;
  auto take = [&]() {
    if (tag == center_tag) ++tag;
    return tag++;
  };
  for (int d = 0; d < 6; ++d)
    if ((occupied >> d) & 1u) labels[bm::neighbor(0, d)] = take();
  // Ten isolated parking sites (0,3,6,9,12) × (0,3) × {7}, far from the star.
  for (int k = 0; k < particles; ++k) {
    const int next = take();
    if (next > particles) break;
    labels[3 * (k % 5) + bm::L * (3 * (k / 5) + bm::L * 7)] = next;
  }
  try {
    bm::unpack(particles, labels.data(), cells.data());
    return true;
  } catch (const std::invalid_argument& e) {
    if (std::string_view(e.what()) != "BM occupied-neighbor limit exceeded") throw;
    return false;
  }
}

// Use only the small fixture's input positions and transposition. Do not use
// its species string, violation count, or redraw/reject/accept verdict.
std::array<int, 64> read_post(int side, int id) {
  std::string line, sites;
  if (!std::getline(std::cin, line)) throw std::runtime_error("missing input row");
  std::istringstream row(line);
  int l, num, mode, a, b;
  const int v = side * side * side, p = side == 3 ? 10 : 20;
  if (!(row >> l >> num >> mode >> a >> b >> sites) || l != side || num != id ||
      a < 0 || a >= v || b < 0 || b >= v) throw std::runtime_error("malformed input row");
  std::istringstream positions(sites);
  std::array<int, 64> species{};
  for (int k = 1; k <= p; ++k) {
    int x;
    if (!(positions >> x) || x < 0 || x >= v || species[x] ||
        (k < p && positions.get() != ',')) throw std::runtime_error("invalid tag positions");
    species[x] = bm::species(k, p);
  }
  if (positions.peek() != EOF) throw std::runtime_error("extra tag position");
  std::swap(species[a], species[b]);
  return species;
}

void export_side(int side) {
  const int volume = side * side * side;
  int legal = 0, rejected_sites = 0, seam_rescues = 0;
  for (int id = 0; id < 128; ++id) {
    const auto species = read_post(side, id);
    uint64_t bad = 0;
    for (int i = 0; i < volume; ++i) {
      unsigned occupied = 0, wrapped = 0;
      for (int d = 0; d < 6; ++d) {
        const int j = ea::neighbor(side, i, d);
        if (!species[j]) continue;
        occupied |= 1u << d;
        const int stride = d < 2 ? 1 : d < 4 ? side : side * side;
        if (std::abs(i - j) != stride) wrapped |= 1u << d;
      }
      if (!native_star(species[i], occupied)) {
        bad |= UINT64_C(1) << i;
        ++rejected_sites;
        // A separate native verdict identifies cases for which wrapping matters.
        if (wrapped && native_star(species[i], occupied & ~wrapped)) ++seam_rescues;
      }
    }
    legal += bad == 0;
    std::cout << side << '\t' << id << '\t';
    for (int i = 0; i < volume; ++i) std::cout << species[i];
    std::cout << '\t' << bad << '\n';
  }
  if (!legal || legal == 128 || !seam_rescues) throw std::runtime_error("missing fixture coverage");
  std::cerr << "L=" << side << ": " << legal << " legal, " << 128 - legal << " illegal; "
            << rejected_sites << " rejected sites / " << 128 * volume << " checked; "
            << seam_rescues << " become legal when occupied wrap links are removed\n";
}
}  // namespace

int main() try {
  export_side(3);
  export_side(4);
  if (std::cin.peek() != EOF) throw std::runtime_error("unexpected extra input row");
} catch (const std::exception& e) {
  std::cerr << "stencil export failed: " << e.what() << '\n';
  return 1;
}
