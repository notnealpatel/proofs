# Round 2 source inventory: Babcock–Van Tuyl, *Revisiting the spreading and covering numbers*

## Source, version, and coverage

Primary source: Ben Babcock and Adam Van Tuyl, *Revisiting the spreading and covering numbers*, arXiv:1109.5847v2. The arXiv landing page identifies v1 as submitted 27 September 2011 and v2 as the version revised 28 May 2013; it describes v2 as a substantial rewrite and as forthcoming in the *Australasian Journal of Combinatorics*. The local primary source is `/tmp/yah/dl/01a17150-ed55-71aa-ab8a-e84987b5d2e7/arXiv-1109-5847/paper.tex`, 633 lines, SHA-256 `685978c60c95a756b3f03500c1308a46ef7a7f3d5674d48d1ee54b0476dc0ac2`. Its header records an original version in summer 2011, a major revision in fall 2012, and a second revision in winter 2013 (lines 1–8). The TeX title's `Last updated: \today` (line 59) is not usable version metadata; the arXiv landing record is controlling.

I read lines 1–633 in order, including the abstract, all definitions, the example and figure source, the theorem and proof in Section 3, every algorithm step, both tables, implementation comments, the unsuccessful algebraic approach, acknowledgements, and the complete bibliography. This paper contains exactly one `question` environment (lines 292–296) and no use of its declared `conjecture` environment. The historical “Ideal Generation Conjecture” is only named, not stated. The cited papers and OEIS entries were not independently read for this inventory, so attribution and historical-status claims below are paper-relative.

## Definition and dependency map

- **Spreading and covering numbers (lines 85–101).** For `R = k[x₁,…,xₙ]`, `M_d` is the set of degree-`d` monomials and `R₁W = {xᵢm | m ∈ W, 1 ≤ i ≤ n}`. The source defines
  `α_n(d) = max {|W| | W ⊆ M_d, |R₁W| = n|W|}` and
  `ρ_n(d+1) = min {|W| | W ⊆ M_d, R₁W = M_{d+1}}`.
  Here the introductory degree `d` is nonnegative.
- **Monomial graph (lines 138–149).** After fixing positive `n,d`, `S_n(d)` has the degree-`d` monomials as vertices, with distinct monomials adjacent exactly when the degree of their lcm is `d+1`. In exponent-vector form this is precisely `MonomialGraphs.graph n d` on `MonomialGraphs.Vertex n d`. The field is irrelevant to the finite graph.
- **Independent-set terminology (lines 151–155).** “Maximal” means inclusion-maximal. It does **not** mean maximum cardinality. Lemma `graphtranslate` says `α_n(d)` is the cardinality of a *largest* maximal independent set (lines 171–178), hence the usual independence number. In repository terminology this is `MonomialGraphs.independenceNumber (MonomialGraphs.graph n d)`. Its maximizing sets, not all inclusion-maximal sets, are `MonomialGraphs.maximumIndependentSets (MonomialGraphs.graph n d)`, and membership unfolds to `MonomialGraphs.IsIndependent` plus cardinality equal to `independenceNumber`.
- **Clique covers (lines 157–165).** An upward clique associated to a degree-`d-1` monomial `m` consists of all `mxᵢ`. Lemma `graphtranslate` identifies `ρ_n(d+1)` with the minimum number of upward cliques covering `S_n(d+1)` (lines 171–178).
- **Matrix classes (lines 232–287).** The relevant finite set is not the raw set of `2×2` matrices and not a multiset. It is the set of orbits of nonnegative-integer `2×2` matrices of total entry sum `d` under independent permutations of the two rows and of the two columns. Equivalently, the acting group is `Sym(2) × Sym(2)`. Call this quotient `MatrixOrbit(d)` below.
- **Graph symmetry in the covering algorithm (lines 339–371).** This is a different action: `Sym(n)` permutes all variables/coordinates of a monomial. Its vertex orbits correspond to integer partitions of `d` of length at most `n`. It must not be conflated with the row/column subgroup acting on the four entries of a `2×2` matrix.
- **Edge-ideal translation (lines 545–571).** For a finite simple graph `G`, the source uses `dim(T/I(G)) = α(G)`. Thus `α_n(d) = dim(T/I(S_n(d)))`, and adjoining `t` linear forms gives the stated upper estimate via a dimension drop of at most one per form.

## Complete inventory of explicit conjectures, questions, and open requests

### `BV-2013-HIST-IGC` — historical named conjecture, statement unavailable here

**Locator:** Introduction, lines 105–108.

The paper says Geramita, Gregory, and Roberts introduced the spreading and covering numbers to study the “Ideal Generation Conjecture for a set of generic points in `ℙⁿ`,” referring to their Theorem 4.7. This paper gives no statement, quantifiers, or status for that conjecture. It therefore cannot be reconstructed or proposed for formalization from this source alone. It is historical motivation, not the new question asked by Babcock and Van Tuyl.

### `BV-2013-PROSE-EXACT-VALUES` — broad unresolved computation program

**Locator:** Introduction, lines 123–130; difficulty context at lines 207–211.

The authors say that computing new exact values of `α_n(d)` and `ρ_n(d+1)` “remains elusive” and hope their matrix connection and greedy algorithm will aid future attacks. This is an open-ended program, not a proposition: no previously unknown parameter range, target formula, or quantifier is specified. The NP-hardness comment concerns general graph optimization and is offered as an explanation, not as a new conjecture.

### `BV-2013-Q-3.2-BIJECTION` — the paper's sole question

**Locator:** Section 3, lead-in at lines 289–290, Question 3.2 at lines 292–296, and follow-up at lines 298–304.

The source asks:

> “Is there an explicit bijection between the the maximal independent sets of `S_4(d)` and the number of non-negative integer `2×2` matrices with sum of entries equal to `d`, under row and column permutations?”

The preceding theorem (lines 232–236) proves for every `d ≥ 0` only the numerical equality

`α_4(d) = |MatrixOrbit(d)|`.

Its proof derives the parity formulas for `α_4(d)` and matches them to the interleaving description and generating function for A053307 (lines 238–287). The question asks for an explanation by bijection, and the prose says such an explanation might suggest new techniques (lines 298–304). The source does not attribute this question to another author and does not answer it.

This wording is not a precise existence assertion; the formalization analysis below must be applied before selecting any theorem statement.

### `BV-2013-PROSE-PARITY-PATTERN` — unexplained empirical behavior

**Locator:** Section 4.2 comparison prose, lines 499–504.

The authors report that through `d ≤ 24`, except `d=22`, their `n=4` greedy bound is equal to or better than the Hulett–Will bound for even `d`, while the reverse holds for odd `d`, and say they are “not certain why.” This is an explicit explanatory gap, but not a universal conjecture. In particular, the source itself records an exception and does not assert that any parity inequality continues for all larger `d`.

### `BV-2013-PROSE-GGR-OPTIMALITY` — qualitative speculation, not a quantified conjecture

**Locator:** lines 506–513.

Small computations for `n=5,6` are said to perform consistently better than the GGR upper bound, and the authors say this “suggests that the bounds of GGR are far from optimal.” “Far” is undefined, and no asymptotic or pointwise improvement is proposed. This must remain qualitative rather than being silently upgraded to a theorem schema.

### `BV-2013-PROSE-LINEAR-FORMS` — future strategy after an unsuccessful attack

**Locator:** Section 5, especially lines 537–543 and 574–580.

The authors record for future attacks the strategy of choosing linear forms `L₁,…,L_t` so that `dim T/(I(S_n(d)),L₁,…,L_t)` is easier to compute while Lemma `phsop` still bounds `α_n(d)`. Random choices and symmetry-based choices did not improve existing bounds with their resources. This is a method request, not a precise existence claim: “easier,” the allowable dependence of the forms on `n,d`, and the desired strict improvement are all unspecified.

### Material checked but not open in this paper

Lines 267–287 observe that the cited OEIS comment of Paul Barry had no proof there, but the paper immediately supplies a generating-function proof sketch. It is therefore theorem support, not an additional open request. The broad phrases “problem of computing” in the abstract and preliminaries repeat the exact-value program above rather than adding separate questions.

## Evidence of complete theorem and algorithm coverage

- **Abstract and introduction (lines 71–130):** state the matrix-count connection and improved upper-bound algorithm; summarize known `n=1,2` values, exact `α_n` values for `n=3,4`, Curtis's `ρ_3` formula, and prior `ρ_4` bounds.
- **Preliminaries (lines 138–211):** define `S_n(d)`, independent/maximal sets, cliques and upward cliques; Lemma `graphtranslate` gives the two graph translations. The `S_3(3)` example exhibits adjacency, a four-vertex independent set, and four upward cliques. The sentence that the displayed independent set is merely maximal does not by itself prove it has largest size; the claimed value relies on surrounding known results.
- **Section 3 theorem (lines 217–287):** quotes the parity formula for `α_4(d)`, states the all-`d ≥ 0` equality with matrix-orbit count, derives the odd/even polynomial formulas, and gives the A000330/A006527 generating-function interleaving argument for A053307.
- **Greedy Algorithm `covering-orbits` (lines 311–408):** starts with the forced upward cliques containing pure powers; orders coordinate-permutation orbits in reverse lexicographic order; for each uncovered vertex selects a containing upward clique with the fewest already covered vertices; computes vertex frequencies; repeatedly removes a clique having no frequency-one vertex; returns an inclusion-minimal cover and hence an upper bound. It does **not** claim a minimum-cardinality cover.
- **Comparison theorems (lines 412–431):** quote the GGR chain of bounds for all `n,d ≥ 2` and the parity-dependent Hulett–Will upper bounds for `ρ_4(d)` when `d ≥ 5`.
- **Tables and computation report (lines 436–533):** compare bounds for `ρ_4(d)`, `5 ≤ d ≤ 15`, and `ρ_5(d)`, `6 ≤ d ≤ 14`; report the parity observation, tests for `n=5,6`, Macaulay2 versions and cluster resources, and the 83051.40-second `ρ_4(24)` run.
- **Unsuccessful algebraic approach (lines 537–580):** define the edge ideal, identify independence number with Krull dimension, prove Lemma `phsop` by repeated dimension-drop bounds, and report that tested choices of linear forms did not improve existing estimates.
- **End matter (lines 582–633):** acknowledgements and all seven bibliography entries were inspected. No appendix, footnote beyond the implementation links, or concluding conjecture follows Section 5.

## Fidelity audit of the Section 3 question

### 1. “Maximal” and “maximum” cannot be silently exchanged

Lines 151–155 explicitly define *maximal* as inclusion-maximal. But `α_4(d)` is the **size** of a largest such set, equivalently the independence number; it is not the number of maximal sets. The repository object `maximumIndependentSets` contains maximum-cardinality sets only. It cannot represent the family of all inclusion-maximal sets without a new predicate and collection. The question's plural phrase “the maximal independent sets” therefore conflicts with the invariant in the theorem that motivates it.

### 2. A family of sets cannot be bijected with a number

The right side literally says “the number of” matrix classes, which is a natural number. A bijection needs a set/type on both sides. The intended right side is presumably `MatrixOrbit(d)`, the set of equivalence classes. On the left, at least three different types are possible:

1. all inclusion-maximal independent vertex subsets;
2. all maximum-cardinality independent vertex subsets;
3. the vertices of one chosen maximum independent set.

Only interpretation 3 has cardinality `α_4(d)` by definition. The source never says “the vertices of a (largest) maximal independent set,” never chooses such a set, and never states whether the construction should work for every maximum set or for one specially constructed maximum set.

### 3. The parameter quantifier is omitted

The displayed question has free `d`. The immediately preceding theorem is for all `d ≥ 0`, so `∀ d : ℕ` is the most plausible scope, but that is an interpretation and should be recorded as a condition. The preliminaries had fixed positive `d` (line 142), whereas the theorem explicitly includes zero (line 233).

### 4. “Explicit” is mathematical modality, not bare existence

For finite types, the numerical theorem `independenceNumber(graph 4 d) = |MatrixOrbit(d)|` already implies that the vertices of **any** maximum independent set admit some bijection with `MatrixOrbit(d)`. Classical finite-cardinality reasoning can produce an `Equiv` without explaining the relationship. Consequently, an existential Lean proposition asserting merely `Nonempty (s ≃ MatrixOrbit d)` would be a weak reformulation of the theorem already proved in lines 232–287, not a faithful rendering of the request for an explicit/explanatory bijection.

To capture the request, one must prescribe extra data or a criterion: for example a uniform formula/algorithm constructing `s` and the two inverse maps, a naturality/equivariance law, or another source-supported structural property. The paper specifies none of these. “Explicit” cannot be recovered by replacing an existential proof with classical choice and calling the result a construction.

### 5. The obvious orbit projection is a stronger statement and is false

After identifying the four exponent coordinates with the four matrix cells, there is a canonical quotient map

`q_d : Vertex 4 d → MatrixOrbit(d)`.

One might silently repair the question by asking for a maximum independent set on which `q_d` is bijective—an independent transversal of the row/column orbits. That is **not** stated, and it already fails for `d=2`: the unique maximum independent set consists of the four pure powers, while row/column swaps act transitively on the four matrix cells, so all four pure powers have the same image under `q_2`. The restriction is not injective even though both the independence number and the total number of matrix orbits equal four.

### 6. Small exact cases disprove the family readings

The integrated round-2 executable `round2_experiment.py` constructs the graph directly from exponent tuples and LCM-degree adjacency, enumerates maximal cliques of its complement using Sage's exact native enumeration, and independently checks **every vertex subset** for independence and inclusion maximality. Matrix classes are enumerated with the four images under independent row/column swaps. It records:

| `d` | vertices | edges | independence number | maximal-set count | maximum-set count | matrix-orbit count |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 1 | 0 | 1 | 1 | 1 | 1 |
| 1 | 4 | 6 | 1 | 4 | 4 | 1 |
| 2 | 10 | 24 | 4 | 10 | 1 | 4 |
| 3 | 20 | 60 | 5 | 178 | 80 | 5 |

At `d=1`, `S_4(1)=K_4`: its four singleton maximum sets are also exactly its four inclusion-maximal independent sets. Both family readings therefore fail (four versus one). At `d=2`, the four pure powers form the unique maximum set and all lie in a single row/column orbit, which also certifies the rejected canonical-transversal repair.

Reproduction from the repository root:

```sh
SAGEDOC_PYTHON=/opt/sage-10.9/bin/python /opt/sage-10.9/bin/python Proofs/Sorry/Mining/Graphs/round2_experiment.py
```

The actual run used `/opt/sage-10.9/bin/python`, Python 3.14.7, SageMath 10.9, and took 0.33253430103650317 seconds (not a performance guarantee). `round2-experiment-results.json` and `round2-experiment.log` retain software identity, all matrix orbit representatives, every maximal independent-set witness, and exact counts. The all-subsets checks examine 2, 16, 1024, and 1048576 subsets respectively. Orbits are checked to partition all matrices and to be closed under both row/column generators. No graph-isomorphism representatives, heuristics, optimization solver, or transposition quotient is used. `round2-sagedoc.json` retains the successful exact `Graph` lookup; the actual `Graph.cliques_maximal` signature and native enumeration convention were also inspected. These are bounded checks, not a Lean proof or a resolution of the intended explanatory question.

## Recommended formalization and explicit alternatives

Define the matrix side first, without guessing a representative convention:

- `MatrixRep d := {A : Fin 2 → Fin 2 → ℕ // ∑ i, ∑ j, A i j = d}`;
- `MatrixOrbit d` is the quotient of `MatrixRep d` by the action of a pair of permutations `(σ,τ)`, with rows and columns permuted independently.

Then keep the following alternatives visibly separate.

### Alternative A — numerical theorem (faithful to lines 232–287, but not open)

```text
∀ d : ℕ,
  MonomialGraphs.independenceNumber (MonomialGraphs.graph 4 d)
    = Fintype.card (MatrixOrbit d)
```

This is the theorem the paper claims and proves. It reuses the existing graph and invariant exactly, but it does not formalize Question 3.2.

### Alternative B — bare point-level existence (well typed, but too weak for “explicit”)

```text
∀ d : ℕ, ∃ s : Finset (MonomialGraphs.Vertex 4 d),
  s ∈ MonomialGraphs.maximumIndependentSets (MonomialGraphs.graph 4 d) ∧
  Nonempty (s ≃ MatrixOrbit d)
```

By `mem_maximumIndependentSets`, the membership condition is precisely
`MonomialGraphs.IsIndependent (MonomialGraphs.graph 4 d) s` together with
`s.card = MonomialGraphs.independenceNumber (MonomialGraphs.graph 4 d)`.
This alternative therefore reuses `Vertex`, `graph`, `IsIndependent`, `maximumIndependentSets`, and `independenceNumber` rather than redeclaring the graph semantics. But it follows abstractly from Alternative A and finiteness; it does not encode an explicit explanation. Replacing `∃ s` by `∀ s ∈ maximumIndependentSets` is still only cardinality equality, not a stronger combinatorial insight.

### Alternative C — construction data (closest to the prose, but requires a new specification)

Ask for a uniform construction, for every `d`, of:

1. `s_d : Finset (MonomialGraphs.Vertex 4 d)`;
2. a proof that `s_d ∈ MonomialGraphs.maximumIndependentSets (MonomialGraphs.graph 4 d)` (equivalently `IsIndependent` plus size `independenceNumber`);
3. maps `encode_d : s_d → MatrixOrbit d` and `decode_d : MatrixOrbit d → s_d` with both inverse laws;
4. an agreed condition making the construction “explicit” (for example a stated closed formula, a terminating algorithm independent of finite exhaustive choice, or specified equivariance).

This should be represented as actual construction data, not merely as a theorem that some `Equiv` is nonempty. However, condition 4 is absent from the source. It must be supplied and labeled as an editorial interpretation before this alternative is adopted.

### Rejected alternatives

- **Family equivalence:** `(maximumIndependentSets (graph 4 d)) ≃ MatrixOrbit d` is false in the small cases above and also changes “maximal” to “maximum.” An equivalence using all inclusion-maximal sets is false already at `d=1`.
- **Canonical quotient-map transversal:** requiring the coordinate-to-matrix quotient map to restrict to a bijection on a maximum independent set is false at `d=2`.
- **Arbitrary representative selection:** choosing a representative matrix from every orbit and observing that the resulting vertices are as numerous as `α_4(d)` does not prove those representatives form an independent set.
- **Bijection with raw matrices:** this drops “under row and column permutations” and has the wrong cardinality.

## Recommendation: remain blocked rather than silently repair

Do **not** introduce a new conjectural Lean theorem for Question 3.2 from this source as written. The literal family readings are false, while the only automatically true repair—an equivalence between the vertices of a maximum independent set and matrix orbits—is a non-explicit restatement of the preceding cardinality theorem. A source-faithful formalization requires an editorial decision specifying (i) maximum versus inclusion-maximal, (ii) one selected set versus the family of sets, (iii) `∀ d ≥ 0`, and (iv) the structural or computability criterion meant by “explicit.”

If such a decision is made, Alternative C is the recommended target, with Alternative B retained only as a documented weak shadow. Until then, Alternative A may be formalized as the paper's proved numerical theorem, but the sole open question should remain an inventoried ambiguity rather than being silently converted into a different assertion.

## Additional source-fidelity hazards

1. Line 109 writes `α_1(d)=ρ_n(d+1)=1`; context requires `ρ_1(d+1)`.
2. Lines 200–204 call one independent set maximal and one upward-clique cover minimal while using them to justify optimum values. Inclusion maximality/minimality alone does not certify maximum/minimum cardinality.
3. Algorithm 1 has unspecified iteration orders within each orbit and within the cover, and no tie-breaker when several upward cliques contain equally few already covered vertices (lines 394–405). Its output is therefore not uniquely determined by the printed pseudocode. Step 5 also does not say whether frequencies are recomputed after discarding a clique; stale frequencies can make a later deletion test unsound. Its final “minimal” means irredundant/inclusion-minimal, not minimum cardinality.
4. The example factorization `x₁x₂² = (x₁)x₂²` at lines 329–331 does not express the degree-three monomial as a degree-two monomial times a variable. The second displayed factorization `(x₁x₂)x₂` does; the intended other factorization was presumably `(x₂²)x₁`.
5. Section 3's follow-up line 303 says `A053007`; the sequence used everywhere else, and plainly intended there, is `A053307`.
6. The question has a duplicated “the” (line 293), but that typographical error is less important than the maximal/maximum and set/number ambiguities.
7. The theorem's phrase “under row and column permutations” should be encoded as two independent permutations. Simultaneous row-and-column relabeling would define a different quotient.
8. The Section 3 proof validly aims at the coefficient interleaving, but its closing reference to the generating function `t(t+1)/(1-t)^4` requires the index shift implicit in passing to the odd subsequence. That compressed sentence should not be copied as a formal power-series identity without making the shift explicit.
