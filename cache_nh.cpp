// Nishikawa–Hukushima Eq. (1); designated solid-final/cpu/fast.hpp:60–119,148–159.
#include "fast.hpp"
#include <iostream>

namespace {
// [temp.explicit]: usual access checking does not apply to a name used to
// specify an explicit instantiation. Read-only inspection; no header edits,
// ABI guesses, const_cast, audit-as-a-proxy or reconstruction of expected words.
template<bool K> struct CellKey {
  using Ptr = std::vector<uint16_t> Fast<K>::*;
};
CellKey<false>::Ptr member(CellKey<false>);
CellKey<true>::Ptr member(CellKey<true>);
template<class Key, typename Key::Ptr Ptr> struct Expose {
  friend typename Key::Ptr member(Key) { return Ptr; }
};
template struct Expose<CellKey<false>, &Fast<false>::cell>;
template struct Expose<CellKey<true>, &Fast<true>::cell>;

// Fresh masked lattice from the independently replayed bare types. Never ask
// the incremental cache for the value of a mask bit or any reference species.
void repack(Lattice& lat, const std::vector<int>& t) {
  for (int i = 0; i < lat.N; ++i) {
    int mask = 0;
    for (int d = 0; d < 6; ++d) mask |= int(t[lat.nb(i,d)] != 0) << d;
    lat.st[i] = packSite(t[i],mask);
  }
}
struct Spec { const char* name; int kind, geom; bool reverse, high; };
// kind: invalid-self, same, hop, species exchange. geom: any, seam adjacent,
// shared *occupied* neighbor, disjoint nonadjacent. Scan in x-fastest order.
const Spec script[] = {
  {"invalid",0,0,false,false}, {"equal",1,0,false,false},
  {"hop-seam",2,1,false,false}, {"reverse-common-hop",2,2,true,false},
  {"hop-far",2,3,false,false}, {"exchange-seam",3,1,false,false},
  {"exchange-common",3,2,false,false}, {"exchange-far",3,3,false,false},
  {"reject-uphill-hop",2,0,false,true}, {"reject-uphill-exchange",3,0,false,true},
  {"reverse-seam-hop",2,1,true,false}, {"equal-after-moves",1,0,false,false}
};

template<bool K> void run(int L) {
  Lattice ref(L), proposed(L);
  std::vector<int> t(ref.N);
  // Deterministic heterogeneous state, not a random start. Export it verbatim.
  for (int i = 0; i < ref.N; ++i) t[i] = ((i*17 + i/3*11 + i/7) % 13) % 3;
  repack(ref,t);
  const Lattice initial = ref;
  Fast<K> actual(initial);
  const auto raw = member(CellKey<K>{});
  int accepts = 0;
  auto snapshot = [&](const char* name, const Proposal& p, Outcome out) {
    Fast<K> rebuilt(ref);
    actual.audit(ref);
    require(actual.*raw == rebuilt.*raw && actual.energy == ref.energy() &&
            actual.accepted == uint64_t(accepts), std::string("fresh rebuild: ") + name);
    std::cout << L << '\t' << K << '\t' << name << '\t' << p.a << '\t' << p.b << '\t'
              << p.local << '\t' << p.u_hi << '\t' << out.flags << '\t' << out.delta << '\t'
              << actual.energy << '\t' << actual.accepted << '\t';
    for (int v : t) std::cout << v;
    std::cout << '\t';
    for (int i = 0; i < ref.N; ++i) std::cout << (i ? "," : "") << (actual.*raw)[i];
    std::cout << '\t';
    if (std::string(name) == "initial")
      for (int i = 0; i < ref.N; ++i) std::cout << (i ? "," : "") << +initial.st[i];
    else std::cout << '-';
    std::cout << '\n';
  };
  snapshot("initial",Proposal{},Outcome{});
  const std::vector<Threshold> thresholds(1024,Threshold{1,0});
  for (const Spec& s : script) {
    bool found = false;
    for (int a = 0; a < ref.N && !found; ++a) for (int b = 0; b < ref.N && !found; ++b) {
      int kind = a == b ? 0 : t[a] == t[b] ? 1 : !t[a] || !t[b] ? 2 : 3;
      if (s.kind != kind || (kind == 2 && ((t[a] == 0) != s.reverse))) continue;
      bool adj = false, common = false, seam = false;
      for (int d = 0; d < 6; ++d) {
        if (ref.nb(a,d) == b) {
          adj = true;
          int axis = d/2, step = axis == 0 ? 1 : axis == 1 ? L : L*L;
          seam = std::abs((a/step)%L - (b/step)%L) == L-1;
        }
        for (int j = 0; j < 6; ++j)
          common |= t[ref.nb(a,d)] && ref.nb(a,d) == ref.nb(b,j);
      }
      if ((s.geom == 1 && !seam) || (s.geom == 2 && (!common || adj)) ||
          (s.geom == 3 && ref.nearPair(a,b))) continue;
      std::swap(t[a],t[b]); repack(proposed,t); std::swap(t[a],t[b]);
      int delta = proposed.energy() - ref.energy();
      if (s.high && delta <= 0) continue;
      found = true;
      Proposal p{};
      p.a = a; p.b = b; p.valid = a != b;
      p.local = s.geom == 1; p.u_hi = s.high ? 2 : 0;
      // Neither draw equals threshold.hi=1: no EFMA low word is ever drawn.
      Outcome out = actual.attempt(p,thresholds);
      bool accept = kind >= 2 && !s.high;
      auto flags = kind == 0 ? 0u : kind == 1 ? 3u : accept ? 5u : 1u;
      require(p.rng.cursor == 0 && out.flags == flags && delta == out.delta,
              std::string("decision or energy: ") + s.name);
      if (accept) { std::swap(t[a],t[b]); ++accepts; }
      repack(ref,t);
      snapshot(s.name,p,out);
    }
    require(found, std::string("missing fixture: ") + s.name);
  }
}
}
int main() {
  for (int l : {4,5}) { run<false>(l); run<true>(l); }
}
