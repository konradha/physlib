// NH, Nishikawa–Hukushima Eq. (1). Expected energies/deltas come from the
// unchanged solid-final CPU headers. The adapter only rebuilds occupancy masks.
#include "fast.hpp"
#include <array>
#include <iostream>

namespace {
constexpr uint64_t seed = 0x4e485f56454354ULL;
void repack(Lattice& g) {
  for (int i = 0; i < g.N; ++i) {
    int mask = 0;
    for (int d = 0; d < 6; ++d)
      if (siteType(g.st[g.nb(i,d)])) mask |= 1 << d;
    g.st[i] = packSite(siteType(g.st[i]),mask);
  }
}
void emit(Lattice& g, int id, const char* kind, int a, int b, bool local, bool cached) {
  const int h = g.energy();
  std::array<int,3> counts{};
  std::string types;
  for (auto v : g.st) { int t = siteType(v); ++counts[t]; types += char('0' + t); }
  auto post = g;
  std::swap(post.st[a],post.st[b]);
  repack(post);
  std::cout << g.L << '\t' << id << '\t' << kind << '\t' << a << '\t' << b << '\t' << local
            << '\t' << counts[1] << '\t' << counts[2] << '\t' << types << '\t' << h
            << '\t' << post.energy() << '\t';
  if (!cached) { std::cout << "-\n"; return; }
  Fast<true> fast(g);
  int dh;
  if (siteType(g.st[a]) == siteType(g.st[b])) {
    Proposal p; p.a=a; p.b=b; p.valid=local || a!=b; p.local=local;
    auto out = fast.attempt(p,{}); // No acceptance draw on this branch.
    require(out.flags == (p.valid ? 3u : 0u), "not an equal-species hold");
    dh = out.delta;
  } else {
    dh = fast.delta(a,b,local);
    require(dh == Fast<false>(g).delta(a,b,local), "cache variants disagree");
  }
  std::cout << dh << '\n';
  if (g.L == 4) require(dh == post.energy()-h, "cached/full delta disagreement at L=4");
  else require(h == 8 && post.energy() == 8 && dh == 2, "lost L=3 triangle witness");
}
}
int main() {
  for (int L : {3,4}) {
    Lattice g(L);
    uint64_t key=seed + L;
    for (int id=0; id<128; ++id) {
      int n1=1 + splitmix64(key) % (g.N/2);
      int n2=1 + splitmix64(key) % (g.N-1-n1);
      g.init(splitmix64(key),n1,n2);
      auto packed=g.st; repack(g); require(g.st==packed,"initializer mask differs");
      // Stratified probes, NOT trajectory draws: guarantee 128 unlike deltas
      // at L=4, half neighboring proposals and half arbitrary unlike sites.
      bool local=id%2; int a,b;
      do {
        a=splitmix64(key)%g.N;
        b=local ? g.nb(a,splitmix64(key)%6) : int(splitmix64(key)%g.N);
      } while (siteType(g.st[a])==siteType(g.st[b]));
      emit(g,id,"random",a,b,local,L==4);
    }
    auto probe = [&](int id,const char* name,int a,int b,bool local,
                     std::initializer_list<std::pair<int,int>> occupants) {
      std::fill(g.st.begin(),g.st.end(),0);
      for (auto [i,t] : occupants) g.st[i]=uint8_t(t);
      repack(g); emit(g,id,name,a,b,local,L==4 || id==128);
    };
    probe(128,"adjacent",0,1,true,{{0,1},{L-1,1}}); // Triangle only at L=3.
    probe(129,"shared",0,L+1,false,{{0,2},{1,1},{L,2}});
    probe(130,"far",0,L*L+L+1,false,{{0,2},{L*L,1}});
    probe(131,"swap",0,L-1,true,{{0,1},{L-1,2},{1,1}});
    probe(132,"equal",0,L-1,false,{{0,2},{L-1,2}});
    probe(133,"self",1,1,false,{{1,1}});
    probe(134,"empty",0,1,true,{{L,1}});
  }
}
