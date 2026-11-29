import BilinearComplexity.EuclideanBorderRank

set_option autoImplicit false

/-!
# Issue #15: the fixed nine-gate Laderman residual (open scaffold)

## Status and remaining mathematics

This file does NOT prove the conjecture. On 2026-11-29 the live issue and its
only comment still left it open:
* https://github.com/thatnealpatel/proofs/issues/15
* https://github.com/thatnealpatel/proofs/issues/15#issuecomment-5321167500

The precise tensor is R = P1 + P6 + P7 + P8 + P9 + P11 + P12 + P13 + P15,
with one-based gate numbers in the historical visualization. Its displayed
integer presentation proves ordinary rank over ℂ at most 9, hence complex
Euclidean border rank at most 9 (checked below). The issue reports existing
characteristic-zero flattening lower bound 8, so the reported bounds are
8 ≤ border-rank_ℂ(R) ≤ rank_ℂ(R) ≤ 9. The lower bound 8 is background evidence,
not a theorem certified by this scaffold. The remaining declaration
`LadermanNineGate.complexBorderRankNineTarget` is a *definition of a proposition*,
not a proof: exclude this concrete R from the Euclidean closure of rank ≤ 8.
Together with the checked upper bound, it states the missing part of exact
complex border rank 9. There are no `sorry`s, new axioms, or assumed certificates.

The issue also reports exhaustive quotient-syndrome enumeration establishing
ordinary rank 9 over GF(3). This is not a characteristic-zero certificate:
there is no field embedding GF(3) → ℂ; reduction modulo 3 does not transport
arbitrary complex decompositions (or limits), and an ordinary-rank obstruction
in a finite field is not an obstruction to complex border-rank degenerations.
The exact first/third-factor rank-one pencil directions of P7/P12 are structural
clues, not a forced form for every eight-term presentation. Neither this
modular evidence nor those pencils are formalized here. An exact generalized
flattening minor or secant equation excluding R from sigma_8 would suffice;
an exact eight-term degeneration would instead refute the target. No such
characteristic-zero rank-9 certificate is claimed. This fixed-splice question
does not settle connected-component issue #17 or full M3 rank.

## Data provenance and reproducible numbering audit

The integer tables are copied from `Programs/BilinearComplexity/laderman_matrices.sage`
at checkout base 886ad4fc708a40fcd6ce7a9bb69810e1e6b8e5eb. That source cites
Courtois--Bard--Hulme, arXiv:1108.2830, section 2.4, for Laderman's algorithm:
https://arxiv.org/abs/1108.2830 . The historical data named by the issue are pinned at
https://github.com/thatnealpatel/proofs/blob/087278e449d4858362ef27e4989287e521713dfd/cmd/visualize/static/laderman.json
(raw JSON SHA-256: 36cde43a20f470d58d85d6fc2745c67f1d2b50e967c73f7d298d5039e016f1de).

Run `python3 Programs/BilinearComplexity/check_laderman_nine_gate_sources.py`
(or pass a downloaded pinned JSON path for an offline audit). This compares
actual ordered integer factor triples, searching all historical gates rather
than trusting their names. Observed mapping: Sage P01,...,P23 map uniquely to
JSON terms 1,...,23, respectively. Every factor coordinate and all 23 expanded
sparse terms agree exactly. In particular the issue selector maps to Sage
P01,P06,P07,P08,P09,P11,P12,P13,P15, with zero-based indices
[0,5,6,7,8,10,11,12,14]. The audit also checks these Lean tables, selector,
and the full 729-coordinate matrix-multiplication identity against the JSON.
This external source-fidelity audit is distinct from Lean kernel checking.

Sage U/V columns are A/B factors; W columns are output C factors. All three
coordinate lists are row-major (11,12,13,21,22,23,31,32,33). W is transposed
only to store it gate-first, NOT to transpose each output matrix. Historical
JSON factors A/B/C have exactly this order and these roles. No rescaling,
normalization, factor permutation, or coordinate change is used. In particular
these are output coordinates, not the transposed third-factor trace convention
of the project's `matMulTensor`. We do not silently identify those tensors.
The full 23 verified triples are retained as integer data so a later consumer
can use the same gate identities (including #17's historical P1,...,P18).
There is no connected-component rank statement or implementation of #17 here.

## Topology

`Tensor ℂ 9 9 9` is the project's curried coordinate tensor, not an abstract
new tensor type. `entries` flattens it in factor order (A,B,C). The closure in
the target is Mathlib's topological `closure` on
`EntryIndex 9 9 9 → ℂ`, with the standard topology on ℂ and finite Pi topology.
Thus it is exactly Euclidean/entrywise closure on ℂ^729, NOT the discrete
topology of a finite field and NOT polynomial closure by definition. This is
the classical complex border-rank condition. The existing module
`BilinearComplexity.EuclideanBorderRank` supplies the one-way continuity bridge
`borderRankLE_of_mem_closure_rankLocus`. The project's `BorderRankLE` means
polynomial closure; a polynomial-closure lower bound would suffice via that
bridge, but no unproved reverse closure equivalence is used here.
-/

namespace BilinearComplexity.LadermanNineGate

/-- Full gate-first A-input integer coordinates; historical gate P(k+1) is index k. -/
def sourceA : Fin 23 → Fin 9 → ℤ :=
  ![![1, -1, -1, 1, -1, 0, 0, -1, -1],
    ![1, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![-1, 0, 0, -1, 1, 0, 0, 0, 0],
    ![0, 0, 0, -1, 1, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 1, 1, 0],
    ![1, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 1, 0],
    ![1, 1, -1, 0, -1, 1, 1, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 1, 0, 0, 0, 0, 1, 1],
    ![0, 0, 1, 0, 0, 0, 0, 0, 1],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, -1, -1],
    ![0, 0, 1, 0, 1, -1, 0, 0, 0],
    ![0, 0, -1, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 1, -1, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1]]

/-- Full gate-first B-input integer coordinates; historical gate P(k+1) is index k. -/
def sourceB : Fin 23 → Fin 9 → ℤ :=
  ![![0, 0, 0, 0, -1, 0, 0, 0, 0],
    ![0, 1, 0, 0, 1, 0, 0, 0, 0],
    ![1, -1, 0, 1, -1, -1, 1, 0, -1],
    ![-1, 1, 0, 0, 1, 0, 0, 0, 0],
    ![-1, 1, 0, 0, 0, 0, 0, 0, 0],
    ![-1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, -1, 0, 0, 1, 0, 0, 0],
    ![0, 0, -1, 0, 0, 1, 0, 0, 0],
    ![1, 0, -1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0],
    ![-1, 0, 1, 1, -1, -1, -1, 1, 0],
    ![0, 0, 0, 0, 1, 0, 1, -1, 0],
    ![0, 0, 0, 0, -1, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, -1, 1, 0],
    ![0, 0, 0, 0, 0, 1, -1, 0, 1],
    ![0, 0, 0, 0, 0, 1, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 1, 0, -1],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1]]

/-- Full gate-first C-output integer coordinates; historical gate P(k+1) is index k. -/
def sourceC : Fin 23 → Fin 9 → ℤ :=
  ![![0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 1, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, -1, 0, 1, 1, 0, 0, 0, 0],
    ![0, 1, 0, 0, -1, 0, 0, 0, 0],
    ![-1, -1, -1, 1, 1, 0, 1, 0, 1],
    ![0, 0, -1, 0, 0, 0, 1, 0, 1],
    ![0, 0, 0, 0, 0, 0, -1, 0, -1],
    ![0, 0, 1, 0, 0, 0, 0, 0, -1],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, -1, 0, 0, 0, 0, 1, 1, 0],
    ![0, 0, 0, 0, 0, 0, 1, 1, 0],
    ![1, 1, 1, 1, 0, 1, -1, -1, 0],
    ![0, 1, 0, 0, 0, 0, 0, -1, 0],
    ![0, 0, 1, 1, 0, 1, 0, 0, 0],
    ![0, 0, 0, 1, 0, 1, 0, 0, 0],
    ![0, 0, 1, 0, 0, 1, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1]]

/-- Exactly the nine historical gates of issue #15, using zero-based table indices. -/
def residualGates : Fin 9 → Fin 23 := ![0, 5, 6, 7, 8, 10, 11, 12, 14]

noncomputable section

/-- The selected A factors, with the canonical integer-to-complex coefficient map. -/
def residualA : Fin 9 → Fin 9 → ℂ := fun s i => (sourceA (residualGates s) i : ℂ)

/-- The selected B factors; no interchange with the output factor. -/
def residualB : Fin 9 → Fin 9 → ℂ := fun s j => (sourceB (residualGates s) j : ℂ)

/-- The selected output factors in row-major output order. -/
def residualC : Fin 9 → Fin 9 → ℂ := fun s l => (sourceC (residualGates s) l : ℂ)

/-- One fixed historical gate over ℂ, in the source's A/B/output convention. -/
def gateTensor (g : Fin 23) : Tensor ℂ 9 9 9 := fun i j l =>
  (sourceA g i : ℂ) * (sourceB g j : ℂ) * (sourceC g l : ℂ)

/-- The *concrete* nine-gate residual R, not a tensor parameterized by arbitrary data. -/
def residualTensor : Tensor ℂ 9 9 9 := fun i j l =>
  ∑ s : Fin 9, residualA s i * residualB s j * residualC s l

/-- The selected factor sum is exactly the sum of the historical gates. -/
theorem residualTensor_eq_gate_sum :
    residualTensor = fun i j l => ∑ s : Fin 9, gateTensor (residualGates s) i j l := rfl

/-- Checked nine-term ordinary-rank upper bound for this concrete complex tensor. -/
theorem residual_rankLE_nine : RankLE residualTensor 9 :=
  ⟨residualA, residualB, residualC, rfl⟩

/-- Checked polynomial-closure upper bound; not a closure-equivalence assertion. -/
theorem residual_borderRankLE_nine : BorderRankLE residualTensor 9 :=
  residual_rankLE_nine.borderRankLE

/-- Checked classical complex border-rank upper bound in the standard finite Pi topology. -/
theorem residual_mem_closure_rankLocus_nine :
    entries residualTensor ∈ closure (rankLocus ℂ 9 9 9 9) :=
  subset_closure ⟨residualTensor, residual_rankLE_nine, rfl⟩

/-- OPEN: the missing lower bound for exact complex border rank 9 of the fixed R.
This names the unsolved proposition; it does not assert it or assume it. -/
def complexBorderRankNineTarget : Prop :=
  entries residualTensor ∉ closure (rankLocus ℂ 9 9 9 8)

/-! Small kernel-checked selector, sign, factor-role, and tensor-coordinate regressions.
The external audit covers *all* copied integer entries; these checks are not a
replacement for that source-fidelity comparison. -/

example : residualGates 0 = 0 := rfl
example : residualGates 2 = 6 := rfl
example : residualGates 6 = 11 := rfl
example : residualGates 8 = 14 := rfl
example : sourceA 6 = ![1, 0, 0, 0, 0, 0, 1, 1, 0] := rfl
example : sourceC 11 = ![0, -1, 0, 0, 0, 0, 1, 1, 0] := rfl
example : residualB 0 4 = -1 := by
  change ((-1 : ℤ) : ℂ) = -1
  norm_num
example : residualTensor 0 0 0 = 1 := by
  have h : (∑ s : Fin 9, sourceA (residualGates s) 0 *
      sourceB (residualGates s) 0 * sourceC (residualGates s) 0) = 1 := by decide
  simpa only [Int.cast_sum, Int.cast_mul, Int.cast_one, residualTensor,
    residualA, residualB, residualC] using congrArg (fun z : ℤ => (z : ℂ)) h

end
end BilinearComplexity.LadermanNineGate
