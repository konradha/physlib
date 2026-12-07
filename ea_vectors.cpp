// External CPU fixture exporter; the Hamiltonian and neighbor table both come
// from lattice-glass. No sweeps: checkerboard updates require even L.
#include "ea_device_storage.hpp"
#include <iostream>

// Export the bits of one replica as an unsigned site mask, x fastest.
static ea::U site_mask(const ea::U* sites, int volume, int lane) {
    ea::U mask = 0;
    for (int i = 0; i < volume; ++i)
        mask |= ((sites[i] >> lane) & ea::U{1}) << i;
    return mask;
}

static void emit(ea::State s, int word, int lane, int id) {
    const int v = s.c.V, sys = ea::system(s.c, word, 0, 0);
    std::cout << s.c.L << '\t' << id << '\t' << site_mask(s.spin + sys * v, v, lane);
    for (int d = 0; d < 3; ++d)
        std::cout << '\t' << site_mask(s.bond + (3 * word + d) * v, v, lane);
    std::cout << '\t' << ea::full_energy(s, sys, lane) << '\n';
}

int main() {
    for (int l : {3, 4}) {
        const int v = l * l * l; // fits in a 64-bit export mask for both sizes
        const ea::Config c{l, v, 2, 2, 0, 0x45415f56454354ULL, 0};
        ea::Memory mem(c, {1., 2.}, false);
        mem.init(); // fixed Philox seed, independent spin and bond streams
        const auto s = mem.view(false);
        for (int w = 0; w < c.W; ++w)
            for (int lane = 0; lane < 64; ++lane)
                emit(s, w, lane, 64 * w + lane);

        // Three extra probes: the negative bond ends at the lone negative
        // spin (the origin) only if the positive step wraps on this axis.
        std::fill_n(s.spin, v, ea::U{0});
        s.spin[0] = 1;
        for (int d = 0, stride = 1; d < 3; ++d, stride *= l) {
            std::fill_n(s.bond, 3 * v, ea::U{0});
            s.bond[d * v + (l - 1) * stride] = 1;
            emit(s, 0, 0, 128 + d);
        }
    }
    return std::cout.flush() ? 0 : 1;
}
