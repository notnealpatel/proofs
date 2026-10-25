# Round 2 Lean and execution audit: Euclid–Mullin graph

## Audited artifact and evidence boundaries

This is the final parent-integrated audit, extending the writer's audit with the
independent review corrections. Accepted round-1 mathematical files remain unchanged.
The independent full-primary-source review covered the writer's original module and
then the exact integrated delta; see `GraphSemanticReview.md`. Proof compilation,
axiom auditing, source fidelity, finite experimentation and ledger validation are
separate evidence layers.

- Module: `Proofs/Sorry/Mining/NumberTheory/GraphClaims.lean`.
- Namespace: `EuclidMullinGraphClaims`.
- Import: accepted `Sorry.Mining.NumberTheory.EuclidMullin`, reusing actual ordinary
  orbit definitions rather than duplicating them. Chua additions are a separate module.
- Lean: `4.33.0-rc1`, commit `62eed1db4d67327ec8120be05f1a1b0847d74561`,
  `x86_64-unknown-linux-gnu`, Release. `autoImplicit=false` in source and command.
- Final module SHA256: `baec93dc5d5bf9154f8db40bbcd3fa7e918c598fb3e453a320b5ebbf8d283975`.
- Final integrated raw compiler log: **`GraphCompile.log`**, SHA256
  `38092beedc9dc6193d9543b414384a50a258c54faea222c5e5b347063bd796cb`.
  Parent bounded task `graph-final-integrated-check` completed exit0; all output read.
- Primary source: Booker–Irvine, *The Euclid–Mullin graph*,
  **arXiv:1508.03039v2**, 6 March 2016. Source TeX SHA256
  `26419bfa6c19b964e1bf4f8f13e68121734d0708fdd63d603d482e201da25861`.
  Full available text inventory/provenance/limitations are in `GraphSourceAudit.md`.
  No new primary text was fetched for this follow-up.

## Status counts — do not conflate evidence layers

| Layer | Result |
|---|---|
| Complete source inventory | 26 rows: 17 admitted assertions, 3 duplicates/reformulations, 6 blocked questions/heuristics |
| New source assertion declarations | 17, all intentionally admitted in proof bodies; **none proved** |
| New support theorem declarations | 13, all compiled and transitively `sorryAx`-free |
| In-file `#print axioms` records | 30 = 13 supports + 17 source admissions |
| Graph compile warnings/errors | Exactly 17 expected `sorry` warnings; no errors, exit 0 |
| Definitions | Actual arithmetic/path/count/drawing objects; no admitted or opaque placeholder definitions |
| Finite experiment result | Exact bounded checks pass; not a universal proof or kernel certificate |
| Independent semantic review | Full source and exact integrated delta independently reviewed; separate report |

An imported file can contain admitted conjectures without every importing theorem
depending on them. The axiom reports below inspect **transitive dependencies**, not
just whether a local proof body contains the token `sorry`. Here the 13 supports
use only `propext`, and where needed `Classical.choice`/`Quot.sound`; they do not use
`sorryAx`. All 17 source declarations do. No `native_decide`, new axiom, unchecked
external proof certificate, or additional trust mechanism is used for these supports.
`table_progression_counts` uses ordinary kernel-checked `decide`.

## Definitions, source conventions, and representation boundaries

1. `edgePath n P` is recursively the actual ordered path from a **positive** root:
   `[]` requires `0<n`; a cons requires a prime label `p`, `p | n+1`, and the tail
   from `n*p`. `endpoint n P = n * P.prod`. Thus it is not an arbitrary sequence
   assumed to satisfy a desired open conclusion. `reachable` includes the empty path.
2. `children n` is the image of **distinct** prime divisors of `n+1` under `p ↦ n*p`.
   `level 0 = {1}` and `level (k+1)` is the union of all child sets. `levelCount`
   counts distinct node values, not paths. `mem_level_iff` proves exact agreement
   with length-`k` legal paths; it does not merely identify a convenient subset.
3. The accepted ordinary least-factor orbit is reused rather than redefined.
   `ordinaryProduct_mem_level` proves it lies at the corresponding graph level.
   `levelCount_pos` follows without assuming any source coverage conjecture.
4. `primeTuple` is a nodup ordered prime list. Source Definition 2.1's
   congruence-equivalence is represented by equality of the actual positive legal
   root sets, with permutation of labels. Source **Lemma 2.2** proves this
   characterization. `multipleTuple` then requires a distinct equivalent tuple.
   The general CRT converse and the resulting representation equivalence have
   **not** been kernel-translated here. These are identified bridge obligations,
   not additional claimed support proofs or hidden `sorry` definitions.
5. `irreduciblePair` requires distinct prime permutations, a genuine common
   positive legal root, and unequal products for every interior prefix. `loopAt`
   also demands actual paths from its given root. This follows source Definition
   2.7's irreducibility convention. Common extensions are excluded by an interior
   meeting. Ordered pairs double-count an unordered pair, which leaves infinitude
   and the even-pair proportion unchanged. Equivalence to all graph-theoretic loop
   conventions is source-supported, not an extra kernel theorem in this batch.
6. `boundedPrimeLists` enumerates prime lists of a fixed length with entries below
   a finite bound. `multipleTripleCount` filters genuine multiple triples of
   **strict** real modulus `<X`; `irreducibleModulusCount` counts distinct positive
   integer moduli `≤X`; `irreduciblePairCount` counts ordered irreducible pairs
   `≤X`. Bounds use ceiling-plus-one or floor-plus-one and impose the exact real
   inequality in the filter. A tuple's primes are at most its positive product,
   and a prime tuple's length is at most its product. These arithmetic facts make
   the selected cutoffs complete mathematically, but enumeration-completeness
   lemmas have **not** yet been kernel-proved. Counts are not replaced by a
   growth-shaped surrogate. The pair count and modulus count must not be conflated.
7. `largestPrimeFactor N = N.primeFactors.sup id` is totalized to 0 at 0 and 1.
   `rightmostNode 0 = 1` and each next node multiplies by that largest factor of
   `node+1`. `rightmostNode_pos`, `largestPrimeFactor_spec`, and
   `rightmostNode_mem_level` establish that the orbit never applies a prime-factor
   assertion at 0 or 1 and actually follows graph edges. The `sup` definition,
   not an arbitrary selected divisor, supplies the largest-factor tie-breaking.
8. `rightmostResidueCount K a M` counts node indices `0,…,K-1`; the root has index
   zero. The equidistribution assertion concerns **one fixed modulus**, canonical
   unit representatives, and the actual largest-factor branch. The four loop
   classes' joint frequency is inventory G08, a specialization of G07, not a
   eighteenth source admission.
9. `oneChildChain` imposes a singleton child set at every initial node of a finite
   chain; `primeSuccessorChain` instead requires that `node+1` itself is prime.
   A prime power can have only one distinct prime divisor without being prime,
   so the two source formulations are recorded separately. Length counts edges;
   the final endpoint is unrestricted. The unconstrained function tail past the
   finite length is not required to be an infinite graph path.
10. `graphIsPlanar` is a genuine existence-of-plane-drawing proposition: injective
    placement of reachable vertices, simple continuous arcs on `[0,1]`, no vertex
    in an edge interior, and distinct-edge intersections only at endpoints.
    This is **only a definition**, not a theorem, admission, or asserted answer.
    It imposes neither straight-line edges nor uniform separation of infinitely
    many vertices. No kernel equivalence to a library planarity interface has
    been proved. G20 and the modulo-6 side question G21 remain blocked.

For asymptotic assertions, `atTop` is the real-cutoff filter except for level
asymptotics, whose parameter is `k : ℕ`. Existential constants are fixed outside
`Tendsto`, positive, and independent of the cutoff. Real division/logarithm/powers
are totalized at small or negative inputs in Lean, but all asserted limits concern
`+∞`; no finite singular value is being used as a proof. Positivity of every
`levelCount k` is separately proved. G14 preserves the printed additive logarithmic
error, not merely an asymptotic equivalence of leading terms. The source's claim
that G13 and G14 are equivalent is not adopted as a theorem: a reverse implication
from cumulative logarithmic growth to successive ratios is not generally valid.

## Exact source-to-declaration type map: 17 intentional admissions

The following type headers are copied from the audited module, with no proof bodies.
All names are qualified by namespace `EuclidMullinGraphClaims`. Each has proof
`by sorry` and `sorryAx` in its transitive axiom report. Source anchors refer to
TeX line numbering in the pinned v2 source and to the inventory IDs used by the ledger.

### G01 — `graph_contains_every_prime`

Source: §1 ¶2, “does the graph contain every prime?”, 74–82; §4 bullet 1, 1511–1515.

```lean
theorem graph_contains_every_prime :
    ∀ p : ℕ, Nat.Prime p → ∃ n : ℕ, reachable 1 n ∧ p ∣ n + 1
```

### G03 — `unique_paths_below_level_twenty_one`

Source: §1 after Theorem 1.1, “we suspect that any node of lower level ... unique path”, 133–138.

```lean
theorem unique_paths_below_level_twenty_one :
    ∀ (P Q : List ℕ), edgePath 1 P → edgePath 1 Q →
      P.length < 21 → endpoint 1 P = endpoint 1 Q → P = Q
```

### G04 — `infinitely_many_simultaneous_prime_values`

Source: §2.1.2 “By standard conjectures (Schinzel's Hypothesis) ...”, 624–630.

```lean
theorem infinitely_many_simultaneous_prime_values :
    Set.Infinite {x : ℕ | 0 < x ∧ Nat.Prime (x ^ 2 + x + 1) ∧
      Nat.Prime (x ^ 2 + 1) ∧ Nat.Prime (x ^ 3 + x ^ 2 + 2 * x + 1)}
```

### G05 — `infinitely_many_multiple_triples`

Source: **Conjecture 2.6**, 631–633.

```lean
theorem infinitely_many_multiple_triples :
    Set.Infinite {P : List ℕ | P.length = 3 ∧ multipleTuple P}
```

### G06 — `multiple_triples_asymptotic`

Source: paragraph after Conjecture 2.6, 634–642.

```lean
theorem multiple_triples_asymptotic :
    ∃ c : ℝ, 0 < c ∧ Tendsto
      (fun X : ℝ => (multipleTripleCount X : ℝ) /
        (Real.rpow X (1 / 7 : ℝ) / (Real.log X) ^ 3)) atTop (𝓝 c)
```

### G07 — `rightmost_branch_equidistribution`

Source: §2.4 “nodes of the right-most branch ... each residue class ... equal frequency”, 1387–1397.

```lean
theorem rightmost_branch_equidistribution :
    ∀ a : ℕ, a < 115908845 → Nat.Coprime a 115908845 → Tendsto
      (fun K : ℕ => (rightmostResidueCount K a 115908845 : ℝ) / (K : ℝ))
      atTop (𝓝 (1 / (Nat.totient 115908845 : ℝ)))
```

### G09 — `infinitely_many_loops`

Source: **Conjecture 2.17**, 1401–1403.

```lean
theorem infinitely_many_loops :
    Set.Infinite {L : ℕ × List ℕ × List ℕ |
      reachable 1 L.1 ∧ loopAt L.1 L.2.1 L.2.2}
```

### G10 — `table_progressions_met_infinitely_often`

Source: §2.4 after Table 2.3, “each of the residue classes N(P) ... met infinitely often”, 1431–1434.

```lean
theorem table_progressions_met_infinitely_often :
    ∀ row ∈ tableProgressions, ∀ a ∈ row.2,
      Set.Infinite {n : ℕ | reachable 1 n ∧ n % row.1 = a}
```

### G13 — `level_count_ratio_asymptotic`

Source: §4 bullet 2, “leads to the conjecture that ...”, 1558–1560.

```lean
theorem level_count_ratio_asymptotic :
    Tendsto (fun k : ℕ =>
      (levelCount (k + 1) : ℝ) / (levelCount k : ℝ) / Real.sqrt (2 * (k : ℝ)))
      atTop (𝓝 1)
```

### G14 — `log_level_count_asymptotic`

Source: same sentence, “or equivalently ...”, 1560–1561.

```lean
theorem log_level_count_asymptotic :
    Tendsto (fun k : ℕ =>
      2 * Real.log (levelCount k : ℝ) / (k : ℝ) -
        Real.log (2 * (k : ℝ) / Real.exp 1)) atTop (𝓝 0)
```

### G15 — `level_counts_unbounded`

Source: following paragraph, “not even known that X_k is unbounded”, 1562–1564.

```lean
theorem level_counts_unbounded :
    ∀ B : ℕ, ∃ k : ℕ, B < levelCount k
```

### G16 — `arbitrarily_long_one_child_chains`

Source: §4 bullet 3 heading, 1569–1571.

```lean
theorem arbitrarily_long_one_child_chains :
    ∀ length : ℕ, ∃ n : ℕ, reachable 1 n ∧ oneChildChain n length
```

### G17 — `no_eventually_prime_successor_path`

Source: same bullet, “One ... conceivable way ... fail ... n+1 is prime for every node ... sufficiently large level along the path”; “All numerics ... pathology does not occur over Z”, 1572–1583.

```lean
theorem no_eventually_prime_successor_path :
    ∀ nodes : ℕ → ℕ, nodes 0 = 1 →
      (∀ k : ℕ, ∃ p : ℕ, Nat.Prime p ∧ p ∣ nodes k + 1 ∧
        nodes (k + 1) = nodes k * p) →
      ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ¬ Nat.Prime (nodes k + 1)
```

### G18 — `arbitrarily_long_prime_successor_chains`

Source: same bullet, “interesting question whether ... chains ... n such that n+1 is prime”, 1582–1584; positive expectation 1595–1598.

```lean
theorem arbitrarily_long_prime_successor_chains :
    ∀ length : ℕ, ∃ n : ℕ, reachable 1 n ∧ primeSuccessorChain n length
```

### G23 — `irreducible_moduli_asymptotic`

Source: §4 final bullet, (4.2) and “perhaps asymptotic to c X^(5/8)”, 1626–1635.

```lean
theorem irreducible_moduli_asymptotic :
    ∃ c : ℝ, 0 < c ∧ Tendsto
      (fun X : ℝ => (irreducibleModulusCount X : ℝ) /
        Real.rpow X (5 / 8 : ℝ)) atTop (𝓝 c)
```

### G24 — `almost_all_irreducible_pairs_even`

Source: final bullet last sentence, 1635–1638.

```lean
theorem almost_all_irreducible_pairs_even :
    Tendsto (fun X : ℝ => (irreduciblePairCount X true : ℝ) /
      (irreduciblePairCount X false : ℝ)) atTop (𝓝 1)
```

### G12 — `computed_level_count_upper_bounds`

Source: Table 3.1 and §3 numerical expectations, TeX1454–1494.

```lean
theorem computed_level_count_upper_bounds :
    (Finset.range 18).sum levelCount ≤ 4357759 ∧
      (Finset.range 17).sum levelCount ≤ 857458
```

This is a derived restatement of **both** explicit unseen-node bounds. The source's
known totals are 3357759 through17 and 807458 through16 (the `≤4` row contributes
one node at each of levels0..4); add expected remaining bounds1000000 and50000.
These are expectations about actual total graph levels, not a claimed certification
of the source's partial computational dataset. Independent review corrected the
initial mistake of blocking precise admitted statements merely because their proof
data were incomplete. Qualitative residuals remain G12q below.

### Inventory rows deliberately not turned into new admitted theorems

- **I01:** fixed least-factor coverage is the accepted duplicate
  `EuclidMullinClaims.euclidMullin_covers_every_prime` (`booker2016:C1`), not a
  new graph admission. Accepted C2 is unchanged: one finite-seed covering path is
  not the union-of-all-root-path edge coverage assertion G01. More precisely, a
  covering path from finite prime seed of product `S` supplies the **nonseed**
  primes as edges in `G_S`; seed primes already divide every node of `G_S` and
  therefore cannot divide a node plus one. All-prime edge coverage follows from
  such a path only in the empty-seed case `S=1`. Moreover, `S` need not itself be
  reachable in `G_1`. The parent's independent reviewer identified this correction
  to the earlier source-audit wording; the parent's integrated `GraphSourceAudit.md`
  owns that correction and must not be overwritten by the older workspace copy.
- **G02:** umbrella growth question is refined by G13/G14/G15; not a monotonicity
  assertion. **G08:** numerical four-class frequency is a specialization of G07.
- **G11:** rough one-per-million graph-node density has no specified graph measure.
- **G12q:** “fewer still” coprime residual has no numerical bound; “unlikely” to yield
  a lower loop supplies no probability. G03 already records structural uniqueness.
  G12’s two precise bounds are now explicitly admitted above, not left blocked.
- **G19:** “as large as about” longest-chain scale does not specify a precise limit.
- **G20:** polarity-free planarity question; only `graphIsPlanar` is defined.
- **G21:** polarity and normalized progression domain for modulo-6 necessity absent.
- **G22:** unspecified pair-count growth question is not G23's distinct-modulus
  asymptotic. The actual pair count is nevertheless defined for G24.

These preserve all 26 inventory rows; blocked prose is not silently omitted or
repaired by selecting a convenient conjectured answer.

## Exact proved-support types: 13 declarations

Each following declaration has a completed proof and a transitive axiom report
without `sorryAx`. Full raw reports are in `GraphCompile.log`.

```lean
theorem reachable_self (n : ℕ) (hn : 0 < n) : reachable n n
```

```lean
theorem endpoint_cons (n p : ℕ) (P : List ℕ) :
    endpoint n (p :: P) = endpoint (n * p) P
```

```lean
theorem edgePath_pos (n : ℕ) (P : List ℕ) (h : edgePath n P) : 0 < n
```

```lean
theorem edgePath_endpoint_pos (n : ℕ) (P : List ℕ) (h : edgePath n P) :
    0 < endpoint n P
```

```lean
theorem endpoint_append (n : ℕ) (P Q : List ℕ) :
    endpoint n (P ++ Q) = endpoint (endpoint n P) Q
```

```lean
theorem edgePath_append (n : ℕ) (P Q : List ℕ) :
    edgePath n (P ++ Q) ↔ edgePath n P ∧ edgePath (endpoint n P) Q
```

```lean
theorem mem_level_iff (k m : ℕ) :
    m ∈ level k ↔ ∃ P : List ℕ, P.length = k ∧ edgePath 1 P ∧ endpoint 1 P = m
```

```lean
theorem ordinaryProduct_mem_level (k : ℕ) :
    EuclidMullinClaims.ordinaryProduct k ∈ level k
```

```lean
theorem largestPrimeFactor_spec (N : ℕ) (hN : 1 < N) :
    Nat.Prime (largestPrimeFactor N) ∧ largestPrimeFactor N ∣ N
```

```lean
theorem rightmostNode_pos : ∀ k : ℕ, 0 < rightmostNode k
```

```lean
theorem rightmostNode_mem_level (k : ℕ) : rightmostNode k ∈ level k
```

```lean
theorem levelCount_pos (k : ℕ) : 0 < levelCount k
```

```lean
theorem table_progression_counts :
    tableProgressions.length = 18 ∧ (tableProgressions.map (fun row => row.2.length)).sum = 42
```

## Reproducible compilation and raw output

Commands from the assigned workspace, with no root build-file modification:

```bash
mkdir -p /tmp/graph-lean-lib/Sorry/Mining/NumberTheory &&
lake env lean -DautoImplicit=false \
  -o /tmp/graph-lean-lib/Sorry/Mining/NumberTheory/EuclidMullin.olean \
  Proofs/Sorry/Mining/NumberTheory/EuclidMullin.lean \
  > /tmp/graph-dependency-check.log 2>&1 &&
lake env bash -c 'export LEAN_PATH=/tmp/graph-lean-lib:$LEAN_PATH; lean -DautoImplicit=false Proofs/Sorry/Mining/NumberTheory/GraphClaims.lean' \
  > /tmp/graph-first-check.log 2>&1
```

The dependency build succeeded. First and second graph passes failed while writing
support proofs; those failures were not counted as successful validation. The
successful third graph pass reused that unchanged compiled dependency:

```bash
lake env bash -c 'export LEAN_PATH=/tmp/graph-lean-lib:$LEAN_PATH; lean -DautoImplicit=false Proofs/Sorry/Mining/NumberTheory/GraphClaims.lean' \
  > /tmp/graph-third-check.log 2>&1
```

It was run as bounded task `graph-third-compile` with a 600-second timeout and
returned **exit 0**. Source declarations had elaborated earlier; proof-development
failures were corrected rather than left as extra admissions. The retained output
is an exact copy of `/tmp/graph-third-check.log`, not an edited warning summary.

The historical writer commands above explain development only. The final exact
parent-integrated command (bounded task600s, exit0) is:

```bash
lake env bash -c 'LEAN_PATH=Proofs:$LEAN_PATH lean -DautoImplicit=false Proofs/Sorry/Mining/NumberTheory/GraphClaims.lean' \
  > Proofs/Sorry/Mining/NumberTheory/GraphCompile.log 2>&1
```

`GraphCompile.log` now retains this final output:30 named axiom reports,13 supports
without sorryAx and17 source admissions with sorryAx, exactly17 sorry warnings and
no errors. Only ordinary propext/Classical.choice/Quot.sound axioms occur in support
reports. Actual exit0 and the complete output were both checked.

## Exact bounded experiments

Script: `GraphExperiments.py`. Intended environment: Sage **10.9** via
`/opt/sage-10.9/bin/python`, not the unsupported `sage -python` wrapper.
Focused `sagedoc factor` with `SAGEDOC_PYTHON` set to this interpreter returned the
exact `factor(n, proof=None, ...)` API and documented proof flags. Runtime arithmetic
uses `proof.all(True)`, `factor(ZZ(n), proof=True)`, independently checks product
reconstruction, and verifies every returned factor with `is_prime(proof=True)`.
No floating-point, probable-prime-only, or heuristic primality result is accepted.

The initial experiment invocation failed before arithmetic because the imported
version-reporting function was treated as a module. It was corrected; a successful
intermediate invocation emitted a deprecation warning for the version function.
The final script imports the documented version string from `sage.version`; its
final invocation succeeded without that warning. These version-printing corrections
do not affect the arithmetic tests or the mathematical module.

Original final invocation (bounded task `graph-final-experiments`, 600 seconds):

```bash
/opt/sage-10.9/bin/python Proofs/Sorry/Mining/NumberTheory/GraphExperiments.py \
  > /tmp/graph-final-experiments.log 2>&1
```

During this follow-up the saved log was read in full and ended with the all-checks
passed marker. To confirm current exit status and retain a durable repository log,
the identical script was rerun as bounded task `graph-audit-experiment-confirm`
(600 seconds), **exit 0**:

```bash
/opt/sage-10.9/bin/python Proofs/Sorry/Mining/NumberTheory/GraphExperiments.py \
  > Proofs/Sorry/Mining/NumberTheory/GraphExperiments.log 2>&1
```

The parent strengthened execution provenance without changing mathematics: the
script now prints actual Python path/import success, proof-enabled Sage version,
all42 concrete path-pair witnesses and endpoints, and measured runtime. The final
bounded task `graph-witness-log` completed exit0 using the same explicit interpreter.
Current complete raw output is `GraphExperiments.log` (not byte-identical to the
historical writer output). It records levels0..8=[1,1,1,1,1,2,4,9,24], roots19/29,
42 exact table witnesses, largest-factor labels[2,3,7,43,139,50207], all-checks-passed,
and elapsed arithmetic runtime0.011388 seconds. It does not claim reachability of
those42 witness roots from1 or any infinite occurrence.

### What the finite checks establish, and what they do not

- Levels 0–8 are computed by exact factorization and deduplicating node sets,
  obtaining `[1,1,1,1,1,2,4,9,24]`. This checks conventions and early values,
  **not** uniqueness through level 20, any later level count, or growth.
- At root 19 the tuples `(2,3,5)` and `(5,3,2)`, and at root 29 the tuples
  `(3,2,5)` and `(5,2,3)`, are legal and irreducible by exact prefix arithmetic.
  These are finite source tuple examples, not infinitely many multiple triples.
- The script parses the **literal Lean table**, rather than a second hand-copied
  table. For every one of the 42 residue representatives it certifies positive
  canonical unit range, squarefree modulus factorization, and at least two prime
  permutations giving irreducible paths from that representative. This tests
  transcription and actual path meaning. It does **not** certify reachability of
  those representatives from 1 or infinitely many reachable representatives.
  Thus it is not a proof of G09 or G10.
- First six largest-factor labels equal `[2,3,7,43,139,50207]`. This checks the
  intended tie-breaking and root indexing, not equidistribution or prime coverage.
- Sage execution is exact computational evidence, **not a Lean kernel proof**;
  the script has no theorem-dependency role. No universal assertion is inferred
  from its finite agreement. The 253-digit blocking composites and level-21
  collision certificates were not checked by this script.

## Remaining research frontier, not pending integration fixes

- CRT/congruence equivalence, distinct labels/root coprimality, product/length facts
  and enumeration completeness remain explicit future kernel bridges. The source
  proves the representation characterizations, but this batch does not claim those
  additional Lean proofs. No support theorem depends on an admitted conjecture.
- Polarity/measure gaps remain blocked. No planarity answer, rough graph density,
  maximum-chain limit or unspecified pair-count growth was invented.
- Independent review corrections (seed-edge exceptions and G12 numerical coverage)
  are integrated; accepted C2 remains unchanged. Parent final validation/counts and
  durable Round3 actions are recorded in `Round2Outcome.md` and `manifest.json`.

No source conjecture is proved here. Elaboration and axiom audits do not settle the
17 admitted assertions. No further primary paper was selected during integration.
