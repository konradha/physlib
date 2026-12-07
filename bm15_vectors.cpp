// Expose the *unchanged* independent full post-swap oracle and its C ABI
// replay helpers in this translation unit. Only the test CLI's name changes;
// neither the sampler nor the oracle is reconfigured for another geometry.
#define main bm_exact_cli
#include "tests/bm_exact.cpp"
#undef main
#include <iostream>

namespace {
void emit(int id) {
  static_assert(L == bm::L && L == 15 && N == bm::N);
  constexpr int P=10;
  std::array<Tag,N> tags{};
  // Translate, rotate, and reflect targeted fixtures through periodic seams.
  auto ix = [&](int x,int y,int z) {
    int v[3]{x,y,z}; int r=id/8;
    int k=(r/3)%2 ? -1 : 1;
    auto axis=[&](int a){ return (2*L+k*v[(r+a)%3]+r*(2*a+1)-1)%L; };
    return axis(0)+L*(axis(1)+L*axis(2));
  };
  int a=ix(0,0,0), b=ix(1,0,0), far=ix(4,4,0);
  int move=1;
  switch (id%8) {
    case 0: tags[a]=1; tags[ix(2,0,0)]=2; break; // Legal local seam hop.
    case 1: tags[a]=2; tags[ix(2,0,0)]=1; tags[ix(3,0,0)]=3; break; // Capped bystander.
    case 2: move=0; b=far; tags[a]=1; tags[b]=2; tags[ix(3,4,0)]=3;
            tags[ix(5,4,0)]=4; break; // Illegal occupied exchange.
    case 3: move=0; b=far; tags[a]=1; tags[b]=8; break; // Legal occupied exchange.
    case 4: move=0; b=far; tags[a]=3; tags[b]=2; break; // Distinct tags, same species.
    case 5: tags[a]=1; tags[b]=3; break; // Occupied target is a counted rejection.
    case 6: tags[b]=3; break; // A vacant local source triggers a redraw.
    case 7: move=0; b=ix(1,1,0); tags[a]=2; tags[ix(1,0,0)]=1; break; // Shared neighbor.
  }
  for (int tag=1;tag<=P;++tag) if (std::find(tags.begin(),tags.end(),tag)==tags.end())
    tags[ix((2*tag)%L,(3*tag)%L,6)]=tag;
  validate(tags.data(),P);
  std::array<uint8_t,N> cells;
  bm::unpack(P,tags.data(),cells.data());
  bm::Pair pair{a,b};
  bool counted=bm::eligible(cells.data(),pair,move);
  int verdict=counted ? int(bm::allowed(cells.data(),pair,move)) : -1;
  std::cout << L << '\t' << id << '\t' << move << '\t' << a << '\t' << b << '\t';
  for (int t=1;t<=P;++t) {
    if (t>1) std::cout << ',';
    std::cout << std::find(tags.begin(),tags.end(),t)-tags.begin();
  }
  std::cout << '\t';
  for (int t=1;t<=P;++t) std::cout << bm::species(t,P);
  auto post=tags; std::swap(post[a],post[b]);
  int bad=violations(post.data(),P);
  std::cout << '\t' << bad << '\t' << verdict << '\n';
  auto expected=tags;
  auto outcome=attempt(expected.data(),P,move,{a,b});
  require(verdict==(outcome==Outcome::Skip ? -1 : int(outcome==Outcome::Accept)),"CPU legality/oracle");
  if (verdict==1) bm::apply(cells.data(),tags.data(),pair);
  require(tags==expected,"CPU tag arrays after move");
  std::array<uint8_t,N> rebuilt;
  bm::unpack(P,tags.data(),rebuilt.data()); require(cells==rebuilt,"CPU cached counts after move");
}
}
int main(int argc,char** argv) {
  if (argc!=2) { std::cerr << "usage: bm15_vectors libbm.so\n"; return 2; }
  for (int i=0;i<128;++i) emit(i);
  // On real simulator sweeps compare every final tag and BOTH counters with
  // the alternate repository's full recomputation across every eligible move.
  Backend api(argv[1]);
  for (int move : {0,1}) {
    Batch ref=layered(1010); auto h=checked_open(api,move,ref);
    auto raw0=ref.raw, accepted0=ref.accepted;
    api.check(api.step(h.get(),1)); advance(ref,move,1);
    auto got=snapshot(api,h,ref); compare(got,ref,"BM C ABI one sweep");
    for (size_t j=0;j<got.ids.size();++j)
      std::cerr << "L=15 mode=" << move << " id=" << got.ids[j] << " raw=" << got.raw[j]-raw0[j]
                << " eligible=" << ref.p << " accepted=" << got.accepted[j]-accepted0[j] << '\n';
  }
}
