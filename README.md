# A(39,12,7) = 21

[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-18-000179.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000179)
[PALOMAR-2026-12-18-000179](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000179)

Let $A(n,d,w)$ be the largest cardinality of a set of binary words of
length $n$, all of weight $w$, with pairwise Hamming distance at least $d$.
We prove

$$A(39,12,7)=21.$$

[Brouwer's table](https://aeb.win.tue.nl/codes/Andw.html#d12) lists the
interval 21–22 and supplies a [code of size 21](https://aeb.win.tue.nl/codes/cwc/d12/a39.12.7.21).
Montemanni and Smith report the improvement from 19 to 21 in Table 12
of IDSIA-12-07. The 210 unordered pairs of the code in the online table have distance 12 in 207 cases and distance 14 in three.
The upper bound amounts to excluding 22 words, since every larger code contains
a subcode of size 22.

[Brendan Carroll](https://github.com/SuperDangerous/A-39-12-7/tree/34fb53f397ee3d7455938b687288acb776d2c3a2)
gave a computational proof on 12 December 2026. We claim no priority for the
numerical value 21. This repository gives an independent, self-contained Lean 4
proof. The kernel checks the passage from arbitrary incidences to the catalogue
and both profile exclusions. No code or search data from Carroll's repository
are used.

## Statements

[Challenge.lean](Challenge.lean) imports only the Mathlib modules for Hamming
distance and set cardinality. [Solution.lean](Solution.lean) proves the same
two statements in the namespace `ConstantWeight`. The theorem `sharp_set`
gives attainment and the universal upper bound. The theorem `greatest_size`
expresses both by `IsGreatest` on the set of attainable cardinalities.

| Mathematical object | Mathlib statement | Connection to the finite proof |
|---|---|---|
| Binary word of length 39 | `Fin 39 → Bool` | `Word 39` |
| Code without repetitions | `C : Set (Fin 39 → Bool)` | Membership predicate `fun x => x ∈ C` |
| Number of words | `C.ncard` | `card_eq_ncard` counts a duplicate-free enumeration |
| Weight seven | `(Finset.univ.filter (fun i => x i = true)).card = 7` | `weight_eq_card` |
| Minimum distance | `C.Pairwise (fun x y => 12 ≤ hammingDist x y)` | `hamming_eq_dist` and `code_iff` |
| Exact optimum | `IsGreatest` with greatest element `21` | [`A_39_12_7`](ConstantWeight.lean#L1947) |

## The two profiles

Take the 22 words as points and the 39 coordinates as blocks. A point lies
in seven blocks. If two words meet in $r$ coordinates their distance is
$14-2r$, so each pair is covered at most once. Write $c_i$ for the sizes of
the blocks, $s_i=4-c_i$, and $L$ for the set of uncovered pairs. Counting
incidences and pairs gives

$$\sum_i c_i=154,\qquad \sum_i s_i=2,\qquad \sum_i s_i^2+2|L|=8.$$

The degree of $x$ in $L$ is the sum of $s_i$ over blocks through $x$.
If there is a block of size at least five, each of its points needs a
short block. Those short blocks are distinct by linearity. The positive
deviations therefore sum to at least five and the negative ones have total
magnitude at least three. Equality follows throughout. There are three
quintuples, five triples and no leave. At each point the numbers of incident
quintuples and triples agree. These common multiplicities sum to 15 and
their squares sum to at most $3\cdot5$ by linearity. Thus the 15 points form
a $3\times5$ grid with the quintuples as rows and the triples as columns.

If every block has size at most four, there is one pair or there are two
triples. In the first case only the two points of the pair can have positive
leave degree, yet they already meet. In the second case a point common to the
triples would require two uncovered neighbours and could have none. The
triples are disjoint and the leave matches them to each other.

The two profiles agree with the frequency table of Stanton, Stone and
Ruet d’Auteuil (p. 103), which gives 31 blocks of size four in the grid case.
Remove all blocks of sizes other than four. Forbid pairs already used and
pairs in $L$. The remaining edges must be partitioned into cliques of order
four. [`PackingBound.equivalence`](ConstantWeight/Reduction.lean#L1743)
proves the equivalence in both directions.

### Grid, 31 columns

Each block meets each row at most once and hence contains an exterior point.
Count blocks by the number of their points among the seven exterior points.
The 31 blocks contain 49 exterior incidences and 21 exterior pairs. The only
possible counts for one through four exterior points are $(15,15,0,1)$ and
$(16,12,3,0)$. In the second case the three exterior triples have distinct
host rows.

Colour each exterior pair lying in a block with two exterior points by the
row that the block misses. Each exterior point has five contacts with each
row. These quotas reduce the colourings, up to renaming, to four diagrams.
The two paired blocks through any cell use disjoint exterior pairs and meet
different other rows. Matching them leaves eleven triples of row profiles.
In each, the required singleton contacts are incompatible.
[`GridProof.noGrid`](ConstantWeight/Reduction.lean#L4949) applies to the
original 31-column array.

### Prism, 37 columns

The forbidden edges on the six special points form a triangular prism.
The allowed edges there form a six-cycle. Among the 16 ordinary points,
the 37 blocks leave seven quadruples, six pairs and 24 triangles. Every
ordinary pair occurs in exactly one of these sets. Each special point
requires a **factor** consisting of its two incident pairs and four triangles
that together partition the ordinary points.

Let $S_x$ be the labels of the quadruples containing $x$ and $t_x$ the
number of pair incidences at $x$. The incidence laws imply

$$|S_x|=1+t_x,\qquad t_x\le3,\qquad \sum_x t_x=12,\qquad
  |S_x\cap S_y|\le1\quad(x\ne y).$$

**Supports.** Encode a support by a seven-bit mask $v$. Minimize the list of
priorities $128(4-|v|)+v$ lexicographically over point and quadruple names.
A prefix may overfill a label or admit an improving renaming. Otherwise a
fork must account for every possible next mask. When the excess is exhausted,
the ordered singleton suffix is forced. Two checked permutations match the
result to a catalogue row. The 10,274 prefixes comprise 794 overfull prefixes,
3,552 improvements, 1,754 empty forks, 3,040 nonempty forks and 1,134 row
matches. [`Prism.Frontier.universal`](ConstantWeight.lean#L96) proves coverage
without a minimality assumption on the catalogue.

**Pairs and triangles.** Disjoint supports determine the residual adjacency.
The pair search selects a vertex of positive remaining degree and tries every
eligible neighbour. For each resulting graph the triangle search selects an
edge and accounts for every common neighbour. Moving the chosen column of an
actual partition to the assigned suffix proves the induction step in
[`Prism.rowSound`](ConstantWeight/Reduction.lean#L6159) and
[`Prism.treeSound`](ConstantWeight/Reduction.lean#L5836). Points with identical
supports retain separate labels.

**Obstructions.** Pascal recursion gives a position for each of the 10,626
choices of four triangles, or 2,024 choices of three after fixing one.
Intersecting the masks for the 16 points tests coverage. A triangle in no
factor rules out a lift. So does a pair with fewer than two possible
neighbours. Finally, a factor on two consecutive pairs needs a
triangle-disjoint partner at each end, with a different pair key. Keep the
edges with such support. If every supported edge crosses a split of four
pairs against two, a spanning six-cycle is impossible.

| Search stage | Count |
|---|---:|
| Support rows | 1,134 |
| Pair graphs | 17,298 |
| Triangle partitions | 238,649 |
| Excluded by a missing triangle | 238,440 |
| Excluded by a deficient pair | 65 |
| Excluded by the unequal split | 144 |

These counts describe the labelled search in its chosen order. The upper
bound uses coverage. [`PackingBound.Scan.indexed`](ConstantWeight.lean#L1890)
gives an index below 1,134, a valid relabelled representative, its encoding
and its obstruction for **every** valid input. Transporting the obstruction
back excludes the prism.

All 144 leaves requiring the last test occur in the final pair graph of
the row with key `011601160660`. Their signatures are distinct and they
form one orbit. [`Prism.Hard.oneOrbit`](ConstantWeight.lean#L2594) checks
the relabellings and identifies the supported graph as $K_{2,4}$. This
additional classification is independent of the upper-bound argument.

## Checking the proof

Use Lean 4.36.0 and the Mathlib revision in `lake-manifest.json`.
With the Lean toolchain installed, run from the repository root.

```sh
export LEAN_NUM_THREADS=4
lake exe cache get Mathlib.InformationTheory.Hamming Mathlib.Data.Set.Card
lake --wfail build
lake env lean scripts/Audit.lean
lake env leanchecker Solution
scripts/verify-comparator.sh
```

Within each partition file the calculations run in sequence to bound
peak memory. Lake can build separate files in parallel.

The script runs `lake comparator` with Lean's default kernel, con-ron
(two workers) and NanoDa. It leaves `comparator.json` unchanged.
The default sandbox requires Bubblewrap. On a trusted local checkout
without Bubblewrap, `scripts/verify-comparator.sh --inadvisably-no-sandbox`
disables this isolation. The audit imports the full proof modules, including
private declarations, and allows only `propext`, `Classical.choice` and
`Quot.sound`. The two placeholders in the separate challenge give the
statements for comparison.

[Engine.lean](ConstantWeight/Engine.lean) defines the graph projection and
tree verifier. [Expand.lean](ConstantWeight/Expand.lean) reconstructs pivots,
child labels and lengths at elaboration time from the terminal witnesses in
`Partitions1` through `Partitions8`. The resulting lists of numerals are
checked against the full projection and all required branches. A pivot
heuristic can affect the order of the witnesses but cannot justify dropping
a branch. The build needs no external generator or certificate file.

## References

- A. E. Brouwer, [Bounds for binary constant weight codes](https://aeb.win.tue.nl/codes/Andw.html#d12),
  entry $(39,12,7)$ and [21-word construction](https://aeb.win.tue.nl/codes/cwc/d12/a39.12.7.21).
- A. E. Brouwer, J. B. Shearer, N. J. A. Sloane and W. D. Smith,
  *A new table of constant weight codes*, IEEE Trans. Inform. Theory 36 (1990), 1334–1380.
- R. G. Stanton, D. M. F. Stone and E. A. Ruet d’Auteuil,
  [Packings in Septuples](https://combinatorialpress.com/article/jcmcc/Volume%2010/vol-10-paper%207.pdf#page=7),
  JCMCC 10 (1991), 97–104, p. 103.
- R. Montemanni and D. H. Smith, [Heuristic Construction of Constant Weight Binary Codes](https://aris.supsi.ch/server/api/core/bitstreams/6260d047-dbaf-43dd-911b-82661b398a13/content#page=17),
  IDSIA-12-07, Table 12.
- Brendan Carroll, [A(39,12,7) = 21](https://github.com/SuperDangerous/A-39-12-7/tree/34fb53f397ee3d7455938b687288acb776d2c3a2),
  `SuperDangerous/A-39-12-7`, computational proof, 12 December 2026.
