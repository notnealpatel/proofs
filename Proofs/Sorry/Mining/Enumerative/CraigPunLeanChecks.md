# Craig–Pun Lean checks and transitive admission audit

## Scope and environment

Owned source files only:

* `Proofs/Sorry/Mining/Enumerative/CraigPunClaims.lean`
* `Proofs/Sorry/Mining/Enumerative/CraigPunInventory.md`
* this `CraigPunLeanChecks.md`

No manifest, old source, root configuration, or other subtree was edited.
The one local dependency is the accepted `DongJiClaims.lean`, imported as
`Sorry.Mining.Enumerative.DongJiClaims`. It supplies the actual distinct-part
count `Mining.Enumerative.DongJiClaims.q`, not a new dummy sequence.
The parent handles experiments, graph, dedup and manifest integration.

Toolchain: `leanprover/lean4:v4.33.0-rc1` from `lean-toolchain`.
The module explicitly sets `autoImplicit false`; all checks also used the
command-line option `-DautoImplicit=false`. All potentially long Lean commands
ran through bounded `tool_task` calls with **300-second** timeouts. No full
repository build was needed or claimed.

## Documentation-directed discovery, then compiler probes

`command -v leandoc` returned `/home/exedev/go/bin/leandoc`: **available**.
`leandoc --help` returns the JSON object `{"mode":"miss","matches":[]}`,
not CLI help. Results were treated as objects with `mode`, `matches` and
possible `candidates`, not as arrays.

1. Read accepted `DongJiClaims.lean` / checks, `PartitionClaims.lean`, and
   focused existing `A011558PartitionsDistinctParts.lean` and
   `EulerPentagonalRecurrence.lean`. The A011558 family has restricted allowed
   parts, not unrestricted q; the Euler file uses the identical ordinary
   `Fintype.card (Nat.Partition n)` representation. No named alternative
   ordinary sequence or arbitrary recurrence was substituted.
2. Concept query `polynomial real roots hyperbolic Jensen` returned unrelated
   Chebyshev real-root theorems, **not** a selected Jensen/hyperbolic API.
   Empty/unhelpful hits were not treated as proof of API absence. Chose the
   transparent standard complex-zero condition after exact `Polynomial.aeval`
   / `Polynomial.IsRoot` lookups and compiler probes.
3. Exact `Nat.Partition` exposed its multiset structure and finite instance;
   exact `Nat.find`, `Nat.find_spec`, `Nat.find_min'`, `IsLeast` exposed the
   minimum API. Follow-up exact polynomial names were `Polynomial.aeval`,
   `Polynomial.IsRoot`, `Polynomial.rootMultiplicity`.
   `Polynomial.IsRoot` metadata lacked a signature/body, so `#check/#print`
   settled the type and evaluation definition in the actual environment.
4. Focused mathlib inspection:
   `Mathlib/Combinatorics/Enumerative/Partition/Basic.lean` (structure 57,
   Fintype 206, restricted/distinct/countRestricted definitions immediately
   after it); no broad source search was used to guess constructors.
5. Concept `polynomial coefficient finite sum` returned mostly irrelevant
   hits. Focused inspection of
   `Mathlib/Algebra/Polynomial/{Basic,Coeff,BigOperators}.lean` found
   `Polynomial.finsetSum_coeff`. Exact deprecated alias
   `Polynomial.finset_sum_coeff` had null generated signature; the actual
   camel-case API was settled by successful compiler `#check`, not guessed
   from the deprecated metadata. The coefficient formula uses
   `Polynomial.coeff_C_mul_X_pow` with its checked argument order.
6. The semantic probe initially guessed unavailable `pow_eq_zero`; an exact
   lookup of `sq_eq_zero_iff` supplied the actual signature and the repaired
   probe compiled. This affected only `/tmp/CraigPunFinalAudit.lean`, never
   an admitted support lemma in the source.

The first combined documentation output was large and automatically spilled
once to `/tmp/yah/spill/01a17150-ed55-71aa-ab8a-e84987b5d2e7/bash-YDZfNmx.txt`.
It was inspected by streaming JSON decoding and summarizing `mode` / match
signatures, **not rerun**. Subsequent exact queries were retained under
`/tmp/cp-doc-*.json` and summarized narrowly.

### Actual successful probe signatures

The initial `/tmp/CraigPunProbe.lean` exited **0**. Log:
`/tmp/CraigPunProbe.log`. Among its actual results:

```lean
Polynomial.aeval {R A} [CommSemiring R] [Semiring A] [Algebra R A]
  (x : A) : Polynomial R →ₐ[R] A
Polynomial.IsRoot {R} [Semiring R] (p : Polynomial R) (a : R) : Prop
Polynomial.rootMultiplicity {R} [Ring R] (a : R) (p : Polynomial R) : ℕ
Polynomial.IsRoot.def : p.IsRoot a ↔ Polynomial.eval a p = 0
Nat.find_spec {p : ℕ → Prop} [DecidablePred p] (H : ∃ n, p n) : p (Nat.find H)
Nat.find_min' {p : ℕ → Prop} [DecidablePred p]
  (H : ∃ n, p n) {m : ℕ} (h : p m) : Nat.find H ≤ m
Nat.Partition.partition_zero_parts (p : Nat.Partition 0) : p.parts = 0
Nat.Partition.restricted (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
  Finset n.Partition
Nat.not_dvd_of_pos_of_lt {n m : ℕ} (h1 : 0 < n) (h2 : n < m) : ¬m ∣ n
Polynomial.coeff_C_mul_X_pow (x : R) (k n : ℕ) :
  (Polynomial.C x * Polynomial.X ^ k).coeff n = if n = k then x else 0
```

The final repaired audit also confirmed:

```lean
@Polynomial.finsetSum_coeff :
  ∀ {R : Type u} [Semiring R] {ι : Type v}
    (s : Finset ι) (f : ι → Polynomial R) (n : ℕ),
    (∑ b ∈ s, f b).coeff n = ∑ b ∈ s, (f b).coeff n
```

## Exact commands and outcomes

### Dependency preparation

The local module is not a configured standalone lake target with a prebuilt
olean in this workspace. The approved dependency compile emitted only inside
the owned enumerative subtree; no `.lake` or root outputs were requested:

```sh
set -o pipefail; lake env lean -DautoImplicit=false /tmp/CraigPunProbe.lean \
  2>&1 | tee /tmp/CraigPunProbe.log && \
lake env lean -DautoImplicit=false \
  -o Proofs/Sorry/Mining/Enumerative/DongJiClaims.olean \
  Proofs/Sorry/Mining/Enumerative/DongJiClaims.lean \
  2>&1 | tee /tmp/CraigPunDependency.log
```

Exit **0**. Dependency source unchanged. Exactly its three existing expected
sorry warnings appeared; its five existing support lemmas exclude sorryAx.
The emitted dependency olean is a compiler artifact, not a new source claim.

### Incremental module runs

All module runs used this command form (the log path varied):

```sh
set -o pipefail; LEAN_PATH="$PWD/Proofs${LEAN_PATH:+:$LEAN_PATH}" \
  lake env lean -DautoImplicit=false \
  Proofs/Sorry/Mining/Enumerative/CraigPunClaims.lean \
  2>&1 | tee /tmp/CraigPunClaims-final.log
```

| Run / retained log | Result and interpretation |
|---|---|
| `/tmp/CraigPunClaims-first.log` | **exit 0**, first complete statement batch and 8 initial support theorems elaborated; 12 expected sorry warnings |
| `/tmp/CraigPunClaims-coeff.log` | **exit 1** after adding coefficient supports: broad `simp` rewrote `C` prematurely, so `coeff_C_mul_X_pow` no longer matched and coefficient goal remained unsolved. Failed-run downstream sorryAx reports **do not** certify independent support |
| `/tmp/CraigPunClaims-coeff-repair.log` | **exit 0** after a first `simp only [jensen, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]` followed by range/conditional simplification; coefficient supports now exclude sorryAx; one harmless unused simp-argument linter warning |
| `/tmp/CraigPunClaims-final.log` | **exit 0** after removing that unused argument and adding definition audits. **No errors or linter warnings; exactly 12 expected declaration-uses-sorry warnings** |

### Semantic/printed-type audit

`/tmp/CraigPunFinalAudit.lean` is the final source text followed by semantic
examples and `#print` commands. It checks that the root predicate:

* rejects the zero polynomial (complex i is a zero with nonzero imaginary part);
* rejects `X²+1` (complex i is a nonreal root);
* **accepts `(X−1)²`**, showing repeated roots are not excluded;
* accepts the nonzero constant 1.

It also kernel-checks membership of **all twelve literal table cells** in
`JensenCutoffTable`. This checks transcription of the data graph, **not**
hyperbolicity or minimality of those values.

Printed definitions include `jensen`, `Hyperbolic`, `WeakLogConcaveAt`,
`CubicTuranAt`, `IsLeastJensenCutoff`, both Nat.find cutoff functions and the
real quotient; printed theorem types include the table and recovered
compound/minimum statements. The actual printout confirms the two cp-1 tails
retain their separate **33** and **121** centers, and all six center minima
are **58,17,42** / **185,64,137** with the intended k-order.

First audit log `/tmp/CraigPunFinalAudit.log`: **exit 1**, solely the unknown
scratch-probe identifier `pow_eq_zero`. Replaced it with
`sq_eq_zero_iff.mp hz'` after exact documentation lookup.
Repaired audit command:

```sh
set -o pipefail; LEAN_PATH="$PWD/Proofs${LEAN_PATH:+:$LEAN_PATH}" \
  lake env lean -DautoImplicit=false /tmp/CraigPunFinalAudit.lean \
  2>&1 | tee /tmp/CraigPunFinalAudit-repair.log
```

Repaired audit: **exit 0**, no errors or linter warnings, exactly the same
twelve expected sorry warnings as the source. All four semantic examples and
all twelve literal-cell membership checks elaborated. These probes are
separate from primary-source fidelity review and from bounded integer
experiments; neither elaboration nor checking twelve graph memberships
proves the source conjectures.

For reproducibility beyond the scratch-file lifetime, these are the exact
successful semantic examples (append after the module, reopening its namespace):

```lean
namespace Mining.Enumerative.CraigPunClaims
open Polynomial
example : ¬ Hyperbolic (0 : Polynomial ℝ) := by
  intro h
  have hi := h Complex.I (by simp)
  norm_num at hi
example : ¬ Hyperbolic (X ^ 2 + 1 : Polynomial ℝ) := by
  intro h
  have hi := h Complex.I (by norm_num [Complex.I_sq])
  norm_num at hi
example : Hyperbolic ((X - C 1) ^ 2 : Polynomial ℝ) := by
  intro z hz
  have hz' : (z - 1) ^ 2 = 0 := by simpa using hz
  have hz1 : z = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hz')
  simp [hz1]
example : Hyperbolic (C 1 : Polynomial ℝ) := by
  intro z hz
  norm_num at hz
example : JensenCutoffTable 2 2 32 ∧ JensenCutoffTable 3 2 57 ∧
    JensenCutoffTable 4 2 16 ∧ JensenCutoffTable 5 2 41 ∧
    JensenCutoffTable 2 3 120 ∧ JensenCutoffTable 3 3 184 ∧
    JensenCutoffTable 4 3 63 ∧ JensenCutoffTable 5 3 136 ∧
    JensenCutoffTable 2 4 266 ∧ JensenCutoffTable 3 4 390 ∧
    JensenCutoffTable 4 4 137 ∧ JensenCutoffTable 5 4 294 := by
  norm_num [JensenCutoffTable]
end Mining.Enumerative.CraigPunClaims
```

## Complete theorem and definition axiom audit

The integrated source retains `#print axioms` for **every one of its 26 theorems** and
seven load-bearing support/count/minimum definitions. No theorem audit was
omitted because its body looked elementary. In the successful final module,
write **B** for exactly `{propext, Classical.choice, Quot.sound}` and **S**
for exactly `{propext, sorryAx, Classical.choice, Quot.sound}`. Axiom-set order
is immaterial; no other axioms are present.

### Ten admission-free support theorems: B (no sorryAx)

| Declaration | Actual content |
|---|---|
| `kRegularCount_eq_restricted_card` | subtype cardinality = exact mathlib restricted finset cardinality |
| `kRegularCount_zero` | unique empty restricted partition |
| `kRegularPartitions_nonempty` | actual all-ones restricted partition, for k≥2 |
| `kRegularCount_pos` | actual count positive at every size in intended k-domain |
| `kRegularCount_eq_p_of_lt` | bijective ordinary/restricted count agreement when n<k |
| `jensen_coeff` | exact binomial-weight coefficient, and zero outside j≤d |
| `kregular_jensen_coeff_top_pos` | positive X^d coefficient; no zero/degree-dropped intended polynomials |
| `jensenTail_mono` | rightward extension of any true inclusive tail |
| `weakLogConcaveAt_shift` | center=s+1 index audit for LC |
| `cubicTuranAt_shift` | center=s+1 index/sign audit for cubic |

These do not reference the imported Dong–Ji conjecture theorems or any new
admission. Importing a file containing sorrys does not contaminate unrelated
theorems; the actual transitive audits establish the separation.

### Twelve explicit admitted theorem bodies: S

| Declaration | Status / obligation |
|---|---|
| `chen_cubic_historical` | historical weak ordinary cubic n≥95, reported proved in literature |
| `chenJiaWang_jensen_historical` | historical eventual ordinary degree d≥4 Jensen conjecture |
| `sloane_distinct_eventual_historical` | historical eventual LC on accepted actual q |
| `kregular_jensen_eventual` | source main conjecture / corollary, fixed k,d positive witness |
| `kregular_jensen_minimal_table` | all twelve global tails and leastness claims |
| `ordinary_jensen_eventual` | reported established GORZ existence; admitted dependency for actual ordinary minima |
| `cutoff_stability_conjecture` | fixed d, all sufficiently large k, actual minima equality |
| `cutoff_ratio_eventually_bounded_conjecture` | fixed k, eventual bounded real ratio |
| `cutoff_ratio_possible_convergence_candidate` | qualified “possibly” strengthening, not firm source assertion |
| `recovered_dongJi_cp1` | both weak q tails, direct admission not Euler-derived proof |
| `recovered_dongJi_logConcavity_minima` | three actual least positive-center LC cutoffs |
| `recovered_dongJi_cubic_minima` | three actual least positive-center cubic cutoffs |

Exactly twelve explicit `sorry` proof bodies remain. The table theorem and
compound recovered declarations encode multiple clauses; declaration count
is not a mathematical coverage metric.

### Four checked helpers with admitted dependencies: S

* `ordinaryCutoff_isLeast`: proof term uses Nat.find_spec/min'; transitively
  depends on `ordinary_jensen_eventual`, so it is **not** an admission-free
  proof of ordinary eventuality.
* `regularCutoff_isLeast`: same mechanism, depending on
  `kregular_jensen_eventual`.
* `recovered_dongJi_order_d`: parent integration explicitly reindexes the
  historical ordinary eventual statement to Dong–Ji's `n−1` shift using
  the positive witness `N+1`; depends on `chenJiaWang_jensen_historical`.
* `recovered_dongJi_all_minima`: parent integration combines all three LC
  and all three cubic clauses into the original cumulative DJ-H4 record's
  full conjunction; depends on both admitted recovered minimum theorems.

### Seven audited definitions

| Definition / instance | Axioms |
|---|---|
| `kRegularPartitionsFintype` | B |
| `kRegularCount` | B |
| `p` | B |
| `jensen` | B |
| `ordinaryCutoff` | S (Nat.find after admitted ordinary existence) |
| `regularCutoff` | S (Nat.find after admitted regular existence) |
| `cutoffRatio` | S (both actual minima) |

No arbitrary axiom declaration, unsafe computation, native_decide or external
oracle was introduced. The ten independent supports are kernel-checked;
the twelve conjectural/external theorem admissions and the four dependent
helpers must not be reported as completed mathematical proofs.

## Fidelity and remaining limitations

See `CraigPunInventory.md` for the complete paper-wide inventory, every table
entry, source variables/hypotheses/quantifiers/conclusion-clause map,
publication preview limitations, all historical/resolved statuses, fixed-
parameter asymptotic interpretation, and durable next actions. Important
remaining boundaries:

* No Euler count bridge or quadratic/cubic discriminant bridge is asserted as
  proved. Recovered historical claims use direct faithful admissions instead.
* Source Hermite positive-definite/simple-root conflation is not copied into
  `Hyperbolic`; repeated-root examples are separately compiler-tested.
* Actual minima, not sufficient thresholds or finite last failures, feed the
  asymptotic statements. The minimum definitions depend on admitted existence.
* The real ratio is totalized at denominator zero; degree-one and zero-degree
  entries do not affect atTop. Eventual denominator positivity is not separately
  formalized. The ordinary minimum normalization and weak “possibly” modality
  are explicit in both the module and inventory.
* The publisher full body was inaccessible; full v4 TeX and PDF were read,
  publisher preview was read, but published-body agreement is not claimed.
* Parent-owned exact bounded experiments are not duplicated here and are not
  used as Lean proof dependencies. This file reports actual elaboration and
  dependency audits, not unbounded experimental certification.

## Parent integrated rerun (supersedes writer-local final count)

The original writer checkpoint had24 theorems. Parent integration adds only
`recovered_dongJi_order_d` and `recovered_dongJi_all_minima`, both with explicit
axiom reports and no additional sorry bodies. Final module: **26 theorems =
10 independent +12 explicit admissions +4 admission-dependent helpers**.
`Round3Checks.lean` separately imports the actual compiled module (rather than
pasting a renamed copy) and checks rejection of zero and X²+1, acceptance of
repeated-root (X−1)² and constant1, all12 table memberships, and printed full
compound/reindexed theorem types. Parent commands use `-DautoImplicit=false`.

The final module and imported semantic-check command both exited0. Final
`/tmp/enumerative-round3-craigpun-lean.log` has exactly12 expected sorry warnings
and all33 axiom reports (26theorems+7definitions); no errors or other warnings.
`/tmp/enumerative-round3-semantic-lean.log` has no errors/warnings. Across the
three actual count/claim modules: **52theorems =31 independent +17 explicit
admissions +4 checked-but-transitively-admitted helpers**. The binary table
refutation remains independent. See `Round3Review.md` for reproducible integrated
commands, source/provenance review and exact ledger/preservation audit.
