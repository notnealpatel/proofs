# ROUND4: degree-two Jensen / weak log-concavity bridge

## Scope and delivered mathematics

Only `Round4Bridge.lean` and this report are new deliverables. Accepted files
and `manifest.json` are not edited. This closes **one** unpaid mathematical
bridge, with **three fully proved support declarations**, zero admissions,
zero new axioms, and zero source conjectures proved:

1. `hyperbolic_quadratic_iff`: for real `a b c` with `a ≠ 0`,
   `Hyperbolic (C a * X^2 + C b * X + C c) ↔ 0 ≤ b^2 - 4*a*c`.
2. `jensen_two`: exact expansion of the accepted Jensen sum into a quadratic.
3. `kregular_jensen_two_iff_weakLogConcaveAt`: the requested bridge on the
   **actual accepted count**, for every `k n : ℕ` with `2 ≤ k`:

```lean
Hyperbolic (jensen (kRegularCount k) 2 n) ↔
  WeakLogConcaveAt (kRegularCount k) (n + 1)
```

No assumption of eventuality, log-concavity, a numerical cutoff, an Euler
bijection, or any admitted source assertion is used. No include/exclude,
cubic, tail, least-cutoff, or asymptotic development is attempted.

## Source-to-definition audit

Primary version: Craig–Pun, **arXiv:1911.05264v4**, 20 August 2021,
DOI `10.1007/s40993-020-00228-8`. Retained source inspected directly:
`/tmp/yah/dl/01a17150-ed55-71aa-ab8a-e84987b5d2e7/arXiv-1911-05264/main.tex`,
SHA256 `917d2a8fcfc85ecdd7080a0b6837c718142eca3615cd537347f8f88815cab379`.
This is support for the accepted representation, not a new paper round.
Read accepted `CraigPunClaims.lean`, `Round3Checks.lean`, `Round3Review.md`.

| Source clause / location in main.tex | Actual Lean meaning |
|---|---|
| Weak LC, line 821: `a_m² ≥ a_(m−1) a_(m+1)`, `m≥1` | Accepted `WeakLogConcaveAt`, an integer inequality and positive center. Here `m=n+1`, so the neighbors are exactly `n` and `n+2`. |
| Jensen formula (1.1), lines 825–827 | Accepted `jensen`, over `Polynomial ℝ`, degree parameter fixed to 2, shift `n`, with weights `1,2,1`. Proved expansion is `p_k(n+2) X² + 2 p_k(n+1) X + p_k(n)`. |
| Hyperbolic means every root real, line 839 | Accepted `Hyperbolic`: **all complex zeros** have imaginary part zero. Double roots are allowed. No simple-root or positive-definite claim from the source is used. |
| `k≥2`, parts not multiples of k, line 851 | Accepted finite subtype of `Nat.Partition n`, multiset positive parts summing to `n`, with `∀ a∈parts, ¬ k∣a`; repeated allowed parts remain allowed. Count is `Fintype.card`, not a recurrence or distinct-part surrogate. |
| Empty-size boundary | Accepted count has `p_k(0)=1`. The theorem includes shift 0 and hence center 1; it never compares at center 0 or silently uses truncated subtraction there. |
| Genuine quadratic | Accepted positivity `kRegularCount_pos k (n+2) hk` gives a nonzero real leading coefficient, so neither zero polynomial nor degree drop occurs. |

All object meanings and quantifiers come from accepted definitions, not new
representations. The arbitrary sequence in `jensen_two` is only a reusable
expansion lemma; the endpoint explicitly specializes to `kRegularCount k`.
Integer-to-real casts reflect the signed weak inequality exactly; no natural
subtraction or strict inequality replaces it.

### Mathematical argument

For a genuine real quadratic, first obtain a complex square root of the
discriminant (`IsAlgClosed.exists_pow_nat_eq`) and hence a complex root
(`exists_quadratic_eq_zero`). If all complex roots are real, take the real
part of this root's equation. The discriminant equals the real square
`(2*a*z.re+b)^2`, so is nonnegative.

Conversely, for a nonnegative discriminant, its real square root squares to
it. The field quadratic formula (`quadratic_eq_zero_iff`) says every complex
root is one of `(-b ± sqrt(discriminant))/(2*a)`. Both are real, including
when the discriminant is zero. This also works for negative nonzero `a`.

Expanding Jensen at degree 2 gives discriminant
`4 * (p_k(n+1)^2 - p_k(n)*p_k(n+2))`. Nonnegativity is exactly weak LC
at **center n+1**. Positivity of the actual leading count discharges the sole
quadratic hypothesis. The accepted `weakLogConcaveAt_shift` proves the
natural-index reindexing and positive-center clause.

## Focused API discovery

`/home/exedev/go/bin/leandoc` is available. `--help` was interpreted as an
identifier lookup and returned `{"mode":"miss","matches":[]}` rather than
CLI help. Concept requests were whitespace-containing strings:

```text
real quadratic polynomial complex roots discriminant
Complex exists square root
polynomial C natural cast
```

These returned objects with `mode: search` and large `matches` lists; outputs
were retained and narrowed locally, not retried after spill. First two dumps:
`/tmp/yah/spill/01a17150-ed55-71aa-ab8a-e84987b5d2e7/bash-SjNSUYA.txt`
and `.../bash-ZjYWjhQ.txt`; cast dump `/tmp/round4-leandoc-cast.json`.
Focused exact lookups then returned signatures/docs/bodies for:
`exists_quadratic_eq_zero`, `discrim`,
`discrim_eq_sq_of_quadratic_eq_zero`, `IsAlgClosed.exists_pow_nat_eq`,
`Polynomial.C_ofNat`, `Polynomial.C_mul`.
`Complex.sq_sqrt` and `Polynomial.C_numeral` missed; misses were **not**
treated as API absence. Focused source inspection was limited to the
identified `Mathlib/Algebra/QuadraticDiscriminant.lean` and
`Mathlib/Analysis/RCLike/Sqrt.lean`. No broad repository API search was needed.
Actual compiler `#check` probes are retained in the final module for the
load-bearing quadratic/square-root/coercion signatures. No Sage was needed.

## Actual bounded compiler commands

All compiler calls ran through bounded background `tool_task`, with 180–240s
timeouts, from the assigned workspace, Lean `v4.33.0-rc1`. Every call used
`-DautoImplicit=false`; the module also sets that option explicitly. Pipes
used `set -o pipefail` and output was inspected.

Build accepted dependencies (one bounded task, both exit 0):

```sh
set -o pipefail
lake env lean -DautoImplicit=false \
  -o Proofs/Sorry/Mining/Enumerative/DongJiClaims.olean \
  Proofs/Sorry/Mining/Enumerative/DongJiClaims.lean \
  2>&1 | tee /tmp/round4-dongji.log
LEAN_PATH="$PWD/Proofs${LEAN_PATH:+:$LEAN_PATH}" \
  lake env lean -DautoImplicit=false \
  -o Proofs/Sorry/Mining/Enumerative/CraigPunClaims.olean \
  Proofs/Sorry/Mining/Enumerative/CraigPunClaims.lean \
  2>&1 | tee /tmp/round4-craigpun.log
```

The dependent second command was joined with `&&` in execution. Exactly
3 + 12 expected `declaration uses sorry` warnings in accepted dependencies;
no errors. The imported module contains admissions, but importing them is
not the same as depending on them: see the new transitive audits below.

Early attempts are not passed off as successful proofs:

* `/tmp/round4-probe1.log`, exit 1: `exact_mod_cast` needed `dsimp [discrim]`
  on the complex discriminant goal. The rest of the real-quadratic proof
  elaborated after that local correction.
* `/tmp/round4-probe2.log`, exit 1: polynomial expansion left `C 2` as a
  ring atom instead of polynomial numeral 2. The printed full endpoint
  proof in that diagnostic log was overly verbose; it does not certify it.
* `/tmp/round4-probe3.log`, exit 1: including `C_mul` in the first
  normalization did not settle the same `C 2` issue.
* `/tmp/round4-probe4.log`, exit 0: an explicit second
  `simp only [Polynomial.C_ofNat]` resolved the mismatch. All three audits
  excluded `sorryAx`; one unused-simp warning was then removed.

Failed attempts' placeholder `sorryAx` audits are **not** final audits.

Final exact module and semantic checks (bounded task; results below):

```sh
set -o pipefail
LEAN_PATH="$PWD/Proofs${LEAN_PATH:+:$LEAN_PATH}" \
  lake env lean -DautoImplicit=false \
  -o Proofs/Sorry/Mining/Enumerative/Round4Bridge.olean \
  Proofs/Sorry/Mining/Enumerative/Round4Bridge.lean \
  2>&1 | tee /tmp/round4-final.log
LEAN_PATH="$PWD/Proofs${LEAN_PATH:+:$LEAN_PATH}" \
  lake env lean -DautoImplicit=false /tmp/Round4Smoke.lean \
  2>&1 | tee /tmp/round4-smoke.log
LEAN_PATH="$PWD/Proofs${LEAN_PATH:+:$LEAN_PATH}" \
  lake env lean -DautoImplicit=false \
  Proofs/Sorry/Mining/Enumerative/Round3Checks.lean \
  2>&1 | tee /tmp/round4-round3checks.log
```

Commands in the final task were joined by `&&`. Final result/output and
artifact cleanup are recorded after task completion below.

## Final observed results and axiom audit

**All three final commands exited 0; no warnings or errors.** The exact
final-module output follows (not an inferred audit from imports):

```text
IsAlgClosed.exists_pow_nat_eq.{u} {k : Type u} [Field k] [IsAlgClosed k] (x : k) {n : ℕ} (hn : 0 < n) : ∃ z, z ^ n = x
exists_quadratic_eq_zero.{u_1} {K : Type u_1} [Field K] [NeZero 2] {a b c : K} (ha : a ≠ 0)
  (h : ∃ s, discrim a b c = s * s) : ∃ x, a * (x * x) + b * x + c = 0
quadratic_eq_zero_iff.{u_1} {K : Type u_1} [Field K] [NeZero 2] {a b c : K} (ha : a ≠ 0) {s : K}
  (h : discrim a b c = s * s) (x : K) : a * (x * x) + b * x + c = 0 ↔ x = (-b + s) / (2 * a) ∨ x = (-b - s) / (2 * a)
discrim_eq_sq_of_quadratic_eq_zero.{u_1} {R : Type u_1} [CommRing R] {a b c x : R} (h : a * (x * x) + b * x + c = 0) :
  discrim a b c = (2 * a * x + b) ^ 2
Real.mul_self_sqrt {x : ℝ} (h : 0 ≤ x) : √x * √x = x
Complex.ofReal_ne_zero {z : ℝ} : ↑z ≠ 0 ↔ z ≠ 0
'Mining.Enumerative.Round4Bridge.hyperbolic_quadratic_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Mining.Enumerative.Round4Bridge.jensen_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'Mining.Enumerative.Round4Bridge.kregular_jensen_two_iff_weakLogConcaveAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Mining.Enumerative.Round4Bridge.kregular_jensen_two_iff_weakLogConcaveAt (k n : ℕ) (hk : 2 ≤ k) :
  Hyperbolic (jensen (kRegularCount k) 2 n) ↔ WeakLogConcaveAt (kRegularCount k) (n + 1)
```

Every delivered support theorem has a transitive `#print axioms` in the
module. Each has exactly `[propext, Classical.choice, Quot.sound]` and no
`sorryAx`. The proof uses ordinary mathlib/Lean foundations, not `native_decide`,
foreign computation, new axioms, or an enlarged trust mechanism. The endpoint
signature above has only `k`, `n`, and `2 ≤ k` as hypotheses.

### Reproducible semantic probe

The scratch file `/tmp/Round4Smoke.lean` compiled with no diagnostics beyond
its six requested axiom prints. It tests a repeated root at discriminant 0,
a negative discriminant, a negative leading coefficient, all three Jensen
weights on a constant sequence, a positive actual leading count at shift 0,
and the exact actual-count boundary reindexing. The probes do not assert
any infinite tail or cutoff. The scratch declarations are **not** additional
delivered support results. Complete executable scratch contents:

```lean
import Sorry.Mining.Enumerative.Round4Bridge
set_option autoImplicit false
namespace Round4Smoke
open Polynomial Mining.Enumerative.CraigPunClaims Mining.Enumerative.Round4Bridge

theorem repeatedRoot : Hyperbolic (C 1 * X ^ 2 + C 2 * X + C 1 : Polynomial ℝ) := by
  apply (hyperbolic_quadratic_iff 1 2 1 (by norm_num)).mpr
  norm_num

theorem nonrealRoots : ¬ Hyperbolic (C 1 * X ^ 2 + C 0 * X + C 1 : Polynomial ℝ) := by
  rw [hyperbolic_quadratic_iff 1 0 1 (by norm_num)]
  norm_num

theorem negativeLeading : Hyperbolic (C (-1) * X ^ 2 + C 0 * X + C 1 : Polynomial ℝ) := by
  apply (hyperbolic_quadratic_iff (-1) 0 1 (by norm_num)).mpr
  norm_num

theorem constantSequence : Hyperbolic (jensen (fun _ => 1) 2 0) := by
  rw [jensen_two]
  simpa using repeatedRoot

theorem actualTopNonzero : (jensen (kRegularCount 2) 2 0).coeff 2 ≠ 0 :=
  ne_of_gt (kregular_jensen_coeff_top_pos 2 2 0 (by decide))

theorem actualShiftZero : Hyperbolic (jensen (kRegularCount 2) 2 0) ↔
    (kRegularCount 2 0 : ℤ) * (kRegularCount 2 2 : ℤ) ≤ (kRegularCount 2 1 : ℤ) ^ 2 := by
  simpa only [weakLogConcaveAt_shift, Nat.zero_add] using
    (kregular_jensen_two_iff_weakLogConcaveAt 2 0 (by decide))

#print axioms repeatedRoot
#print axioms nonrealRoots
#print axioms negativeLeading
#print axioms constantSequence
#print axioms actualTopNonzero
#print axioms actualShiftZero
end Round4Smoke
```

Exact scratch output:

```text
'Round4Smoke.repeatedRoot' depends on axioms: [propext, Classical.choice, Quot.sound]
'Round4Smoke.nonrealRoots' depends on axioms: [propext, Classical.choice, Quot.sound]
'Round4Smoke.negativeLeading' depends on axioms: [propext, Classical.choice, Quot.sound]
'Round4Smoke.constantSequence' depends on axioms: [propext, Classical.choice, Quot.sound]
'Round4Smoke.actualTopNonzero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Round4Smoke.actualShiftZero' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The unchanged `Round3Checks.lean` also exited 0: its examples reject the
zero polynomial and X²+1, accept a repeated root and a nonzero constant,
and check all twelve accepted cutoff-table memberships. Its output is
retained at `/tmp/round4-round3checks.log`; its printed older admitted
statements remain admitted and are not evidence for any new mathematical
claim. The scratch and accepted semantic tests supplement, rather than
replace, the universal kernel-checked equivalence.

## Preservation and completion boundary

The final Lean file was not edited after the successful final compile.
Generated `DongJiClaims.olean`, `CraigPunClaims.olean`, and
`Round4Bridge.olean` are temporary and removed after all checks. All new
permanent files are the two assigned deliverables. No accepted file or
manifest is edited; no revision operation is performed.

The final Lean SHA256 is
`173b0b100db17ea13cd8c92aea1354398677c338385ab52fae39b6fc4ab4756a`.
After cleanup, a direct byte comparison against all files listed by
`jj --ignore-working-copy file list -r 2753a5b3e482a0d8d01ed0cf0d67f3cbb7815c94
Proofs/Sorry/Mining/Enumerative` (read with `jj --ignore-working-copy file show`)
produced:

```text
PASS: all 25 accepted Enumerative files byte-identical to assigned base
PASS: only new files: ['Proofs/Sorry/Mining/Enumerative/Round4Bridge.lean', 'Proofs/Sorry/Mining/Enumerative/Round4BridgeChecks.md']
PASS: no generated compiler artifacts in Enumerative
```

This round proves a local algebraic equivalence on actual partition counts,
not a source eventuality, table minimum, historical conjecture, or Euler
bijection. **Complete support count: 3. New source-conjecture proofs: 0.
New admissions: 0. All 3 support results are independent of source admissions.**
