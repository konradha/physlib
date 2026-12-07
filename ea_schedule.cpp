// Read the actual CPU sweep's per-lane attempt counters, not a second parity loop.
#include "ea_device_storage.hpp"
#include <iostream>

int main() {
  for (int k = 2; k <= 256; ++k) {
    ea::Config c{2, 8, k, 1, 0, 29, 0};
    std::vector<double> temps(k);
    for (int i = 0; i < k; ++i) temps[i] = 1.0 + double(i) / k;
    ea::Memory m(c, temps, false);
    m.init();
    auto s = m.view(false);
    for (ea::U counter : {0x100000001ull, 0x100000002ull}) {
      auto before = m.tries.h;
      ea::cpu_sweep(s, counter);
      std::cout << k << ' ' << counter << ' ';
      for (int t = 0; t + 1 < k; ++t) {
        auto change = [&](int lane, int family) {
          auto i = ea::edge(c, 0, lane, family, t);
          return m.tries.h[i] - before[i];
        };
        auto bit = change(0, 0);
        ea::require(bit <= 1, "edge visited twice in one phase");
        for (int family = 0; family < 2; ++family)
          for (int lane = 0; lane < 64; ++lane)
            ea::require(change(lane, family) == bit, "attempt schedule varies by family/lane");
        std::cout << bit;
      }
      std::cout << '\n';
    }
  }
}
