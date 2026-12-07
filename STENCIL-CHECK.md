# Small periodic BM constraints checked using fixed-side CPU stars

**11,648/11,648 site verdicts and 256/256 whole-packing verdicts agreed.** The expected bits came from actual calls to the alternate `bm::unpack` on tagged **L=15** packings. They are not outputs of an L=3 or L=4 production sampler, nor are they taken from a second implementation of the degree inequality.

| Origin side | Configurations | Sites tested | Legal / illegal packings | Rejected sites | Rejected sites rescued by deleting occupied wrap links |
|---|---:|---:|---:|---:|---:|
| 3 | 128 | 3,456 | 83 / 45 | 65 | 43 |
| 4 | 128 | 8,192 | 80 / 48 | 78 | 41 |

## What the comparison measures

1. Read the initial tag positions and proposed endpoints from `bm-small-reference.tsv` (generator `bm_small_reference.py`, seed `0x424D5F534D414C4C + L`). Use the post-transposition packing, whether or not a dynamics would execute that transposition. The exporter ignores the reference species string, violation count and move verdict. The origin packings retain their exact t154 composition: 10 particles at L=3 and 20 at L=4. They are test inputs, not equilibrium draws.
2. At **every** origin site, including vacancies and seam sites, use the unmodified `ea::neighbor(L,i,d)` in the alternate `native/common/ea_updates.hpp:97–101` to read six occupancy bits. This is the size-parametric primitive wrapped by `bm::neighbor`; the latter itself always uses 15. Use `bm::species` for the center's type. The CPU exporter does not compute a degree-limit verdict from those bits.
3. Build a fresh, actual 15³ tagged input, with exactly ten particles. Reproduce the center species at the origin with tag 0, 1, 2 or 7. Occupy just those of its six `bm::neighbor` sites whose origin-graph bits were set. Use distinct remaining nonzero tags for the leaves and put all unused tags on isolated parking sites. Pass the row to `bm::unpack(10,...)`. Only success or the specific `std::invalid_argument("BM occupied-neighbor limit exceeded")` maps to a verdict. Every other exception fails the export.
4. Store the rejection bit for each origin site; the whole configuration is legal iff no bit is set. `CheckBMStencils.lean` invokes the shipped `BiroliMezard.allowedAt` at **all** sites of the origin `Site L`, compares every CPU bit and compares the conjunction across the whole packing. As a seam-coverage diagnostic only, a second CPU star with occupied wrap links cleared counts the local violations that disappear. No clearance is applied to the archived verdicts.

**Why transplantation works for this observable.** The t154 constraint in Darst–Reichman–Biroli [§II](https://arxiv.org/abs/0911.0479) reads only the center species and the six neighboring occupancy indicators; it does not depend on leaf species or leaf-to-leaf adjacency. All six signed neighbors are distinct at L=3,4,15. In the 15-torus star the six leaves are mutually nonadjacent: distinct leaves differ in two coordinates or by two steps on one axis. Therefore each occupied leaf has degree at most one, allowed for *every* species. Parking sites `(3a,3b,7)`, `0 ≤ a < 5`, `0 ≤ b < 2`, have mutual periodic distance at least three, and their z-coordinate separates them from the center and leaves (`z=0,1,14`). All parking particles are isolated. Each tag 1–10 appears exactly once. Consequently, the only possible constraint failure in the entire `unpack` call is at the center, whose six bits and species were preserved. Since every origin site gets its own test, taking their conjunction checks full-packing legality even at L=3, where opposite neighbors along an axis are themselves adjacent.

**Boundary:** this does not embed an entire small torus into the 15-torus, test any simultaneous multi-site rule, or validate `bm::allowed`, cached updates, proposal clocks, seeded trajectories, stationarity or tag transport. The alternate BM side is fixed at 15. The [separate L=15 tests](MODEL-VECTORS.md) address the actual alternate moves; the original small mathematical fixtures remain independently labeled as such.

## Reproduction and fingerprint

Run `./check-bm-stencils.sh` here with `lake` (pinned Lean 4.36) and `c++` on PATH. Set `PHYSLIB_ROOT` to a checkout with `Physlib.CondensedMatter.LatticeModels.BiroliMezard` built and `LATTICE_EXPLORATION_ROOT` to the alternate checkout, if not their sibling defaults. This command checks input hashes, regenerates CPU records into a temporary directory, compares bytes with the archive, and compares Lean to the fresh outputs. `--export DIR` regenerates the TSV only; `--replay` reads the archive and does not require the native source or compiler.

Observed: Ubuntu GCC 13.3.0 (`-std=c++17 -O2 -Wall -Wextra -pedantic -I<alternate>/native`), Lean 4.36.0 x86_64 Linux (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), no source patches. Alternate source reference [`2a0caa9`](https://github.com/konradha/lattice-exploration/tree/2a0caa993d35020366d0771c5a20adae75c7b881); tested checkout HEAD `972b01fe83de2c74d45f44d0e2a5300532166e60`. The three included native headers had the **same bytes** as at the reference revision:

| Input/output | SHA-256 |
|---|---|
| `native/common/bm.hpp` | `913d539b534d52f72023708f7326bbf7833c14050da5c5a296cdef67c5b67109` |
| `native/common/ea_updates.hpp` | `5d4d8c4500f8b241c308c7b2fc8222d28293f195bbd663cf1b020f00d5a9e226` |
| `native/common/cubic.hpp` | `c9a2b09cecb9ced35c8a25e8f1fedbcf005cde2b7377337f5952e57c9c883b19` |
| Input `bm-small-reference.tsv` | `1ad7889c979eb6930e5e6b00e7663de48be0c98734580ae174e5bdab2149dea9` |
| Exporter `bm_stencil_vectors.cpp` | `cfa3fcd331ca0b94a20c8b085862114614ca099eb9c348802cd6a25192c0d2ae` |
| Lean reader `CheckBMStencils.lean` | `c9a89a81f140464a1e5ebb57d34cd187b4920c29928d20a3a646fb69376286c6` |
| Output `bm-stencils.tsv` | `da5ba968de6879804c740a094acf360caba23454018f4215b26c6b6f93782981` |

Output format (14,374 bytes, 256 rows): tab-separated origin side, zero-based case ID, post-swap species digits in x-fastest site order `x + L*(y + L*z)`, unsigned decimal mask with bit `i` set iff site `i`'s transplanted CPU star was rejected.
