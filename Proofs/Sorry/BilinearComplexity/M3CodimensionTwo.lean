import BilinearComplexity.GlobalRankSearch.M3HyperplaneImages
import BilinearComplexity.GlobalRankSearch.M3FittingPencil
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Issue #38: the codimension-two restriction target (OPEN)

This module is a proposition scaffold, not a proof of the lower bound. All fields
below are arbitrary: there is no characteristic, cardinality, algebraic-closure,
or infinitude assumption. In particular, no normalization by finding a rational
point avoiding all first-factor hyperplanes is used.

There are three different objects here.

* `M3NormalRankAtLeastTwo L` is a **polynomial** minor condition for pencils in
  the normal space `L`. It is not defined as a maximum of ranks at rational
  points. For a two-plane and any basis `F,G`, this is the usual generic normal
  rank >= 2 criterion (a nonzero 2-by-2 minor of `F + X G` over `k[X]`, or over
  `k(X)`). We use the basis-free existential version, allowing any `F,G` in `L`.
  No specialization theorem is assumed or asserted here. Mathematically, the
  basis-free criterion agrees with the chosen-basis criterion because minors
  of `s*F + t*G` are homogeneous quadratics, and dehomogenizing at `s = 1` is
  injective on homogeneous quadratics over every field. A theorem identifying
  this predicate with a function-field `Matrix.rank` API is not formalized here.
* `m3TraceAnnihilator L` is the first-input space `S = L^perp` for the pairing
  `(F,A) ↦ trace(F*A)`, NOT the coefficientwise dot product. The conversion to
  the existing coefficient-matrix API has a transpose, proved below. A normal
  two-plane has a seven-dimensional annihilator over its actual base field.
* `M3CodimensionTwoLowerBound k` excludes honest length-17 decompositions of
  `(A,B) ↦ A*B` on `S × M₃(k)` with output in `M₃(k)`. It is the desired rank
  >= 18 assertion, not border rank, a pencil rank, or full multiplication rank.

The proved bridges use `m3MatrixForm`, `m3DualMatrix`,
`M3HyperplaneRankLE`, and the existing fitting-pencil and substitution theorems.
The image dichotomies in `M3HyperplaneImages` concern a SINGLE nonzero
functional's kernel, not this codimension-two lower bound. Similarly the
repeated-block rank/determinant identities in `M3FittingPencil` do not exclude
length 17 or 18 decompositions.

Two unpaid proposition-valued obligations are named separately: the restriction
bound and the hyperplane-to-two-plane counterexample reduction. Supplying BOTH
would imply the hyperplane bound and then the full rank >= 20 bound. The
conditional theorems at the end do not supply either obligation. The issue's
K5/I7/J5 correction/stabilizer approach (and adjacent issue #40) is not implemented
or assumed here.
-/

set_option autoImplicit false

namespace BilinearComplexity

open scoped Matrix Polynomial

/-- Trace duality in the repository's coefficient convention. Off-diagonal
entries are transposed: the coefficient matrix of `trace(F * ·)` is `Fᵀ`. -/
def m3TraceDual {k : Type*} [Field k] :
    Matrix (Fin 3) (Fin 3) k ≃ₗ[k]
      (Matrix (Fin 3) (Fin 3) k →ₗ[k] k) where
  toFun F := m3MatrixForm Fᵀ
  invFun φ := (m3DualMatrix φ)ᵀ
  left_inv F := by simp
  right_inv φ := by
    apply m3DualMatrix_injective
    simp
  map_add' F G := by
    apply m3DualMatrix_injective
    change m3DualMatrix (m3MatrixForm (F + G)ᵀ) =
      m3DualMatrix (m3MatrixForm Fᵀ) + m3DualMatrix (m3MatrixForm Gᵀ)
    simp
  map_smul' c F := by
    apply m3DualMatrix_injective
    change m3DualMatrix (m3MatrixForm (c • F)ᵀ) =
      c • m3DualMatrix (m3MatrixForm Fᵀ)
    simp

/-- The trace-dual functional evaluates to the actual matrix trace. -/
theorem m3TraceDual_apply {k : Type*} [Field k]
    (F A : Matrix (Fin 3) (Fin 3) k) :
    m3TraceDual F A = Matrix.trace (F * A) := by
  change m3MatrixForm Fᵀ A = _
  rw [apply_eq_sum_m3DualMatrix_mul, m3DualMatrix_m3MatrixForm]
  simp only [Matrix.transpose_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [Finset.sum_comm]

/-- Trace annihilator of a space of normal matrices. Its elements, not its dual,
are the allowed first inputs of the restricted multiplication map. -/
def m3TraceAnnihilator {k : Type*} [Field k]
    (L : Submodule k (Matrix (Fin 3) (Fin 3) k)) :
    Submodule k (Matrix (Fin 3) (Fin 3) k) :=
  L.dualAnnihilator.comap m3TraceDual.toLinearMap

/-- Membership uses the trace pairing with the normal on the LEFT. -/
theorem mem_m3TraceAnnihilator_iff {k : Type*} [Field k]
    (L : Submodule k (Matrix (Fin 3) (Fin 3) k))
    (A : Matrix (Fin 3) (Fin 3) k) :
    A ∈ m3TraceAnnihilator L ↔ ∀ F ∈ L, Matrix.trace (F * A) = 0 := by
  change m3TraceDual A ∈ L.dualAnnihilator ↔ _
  rw [Submodule.mem_dualAnnihilator]
  simp only [m3TraceDual_apply, Matrix.trace_mul_comm A]

/-- Literal bridge to the existing kernel-restriction convention: the trace
annihilator of two named normals is the intersection of the corresponding
trace-functional kernels, whose coefficient matrices are Fᵀ and Gᵀ. -/
theorem m3TraceAnnihilator_span_pair {k : Type*} [Field k]
    (F G : Matrix (Fin 3) (Fin 3) k) :
    m3TraceAnnihilator (Submodule.span k ({F, G} : Set _)) =
      LinearMap.ker (m3TraceDual F) ⊓ LinearMap.ker (m3TraceDual G) := by
  ext A
  rw [mem_m3TraceAnnihilator_iff]
  constructor
  · intro h
    change m3TraceDual F A = 0 ∧ m3TraceDual G A = 0
    constructor
    · rw [m3TraceDual_apply]
      exact h F (Submodule.subset_span (by simp))
    · rw [m3TraceDual_apply]
      exact h G (Submodule.subset_span (by simp))
  · rintro ⟨hF, hG⟩
    have hcontain : Submodule.span k ({F, G} : Set _) ≤
        LinearMap.ker (m3TraceDual A) := by
      apply Submodule.span_le.mpr
      intro M hM
      rcases Set.mem_insert_iff.mp hM with rfl | hM
      · change m3TraceDual M A = 0 at hF
        change m3TraceDual A M = 0
        simpa only [m3TraceDual_apply, Matrix.trace_mul_comm A] using hF
      · have hMG : M = G := Set.mem_singleton_iff.mp hM
        subst M
        change m3TraceDual G A = 0 at hG
        change m3TraceDual A G = 0
        simpa only [m3TraceDual_apply, Matrix.trace_mul_comm A] using hG
    intro M hM
    have hAM : m3TraceDual A M = 0 := hcontain hM
    simpa only [m3TraceDual_apply, Matrix.trace_mul_comm A] using hAM

/-- Dimension bookkeeping for the trace pairing, with no restriction on
characteristic (in particular not the possibly degenerate pairing on sl₃). -/
theorem finrank_m3TraceAnnihilator_add {k : Type*} [Field k]
    (L : Submodule k (Matrix (Fin 3) (Fin 3) k)) :
    Module.finrank k (m3TraceAnnihilator L) + Module.finrank k L = 9 := by
  have he := (LinearEquiv.ofSubmodule' (m3TraceDual (k := k))
    L.dualAnnihilator).finrank_eq
  have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq L
  have hM : Module.finrank k (Matrix (Fin 3) (Fin 3) k) = 9 := by
    simp [Module.finrank_matrix]
  change Module.finrank k (m3TraceAnnihilator L) = _ at he
  rw [he, add_comm]
  simpa only [hM] using hd

/-- A two-plane of normals really gives seven first-input dimensions. -/
theorem finrank_m3TraceAnnihilator_of_two_plane {k : Type*} [Field k]
    (L : Submodule k (Matrix (Fin 3) (Fin 3) k))
    (hL : Module.finrank k L = 2) :
    Module.finrank k (m3TraceAnnihilator L) = 7 := by
  have h := finrank_m3TraceAnnihilator_add L
  omega

/-- An ordinary polynomial pencil; `X` is formal, not a base-field element. -/
noncomputable def m3NormalPencil {k : Type*} [Field k]
    (F G : Matrix (Fin 3) (Fin 3) k) : Matrix (Fin 3) (Fin 3) k[X] :=
  fun i j => Polynomial.C (F i j) + Polynomial.X * Polynomial.C (G i j)

/-- Generic normal rank >= 2, expressed by a nonzero polynomial 2-by-2 minor.
For a two-plane this tests the pencil, NOT just finitely many rational-point
ranks. Repeated row or column indices cannot witness this condition. -/
def M3NormalRankAtLeastTwo {k : Type*} [Field k]
    (L : Submodule k (Matrix (Fin 3) (Fin 3) k)) : Prop :=
  ∃ F ∈ L, ∃ G ∈ L, ∃ i j p q : Fin 3,
    m3NormalPencil F G i p * m3NormalPencil F G j q -
      m3NormalPencil F G i q * m3NormalPencil F G j p ≠ 0

/-- A nonzero minor at a rational matrix in `L` is a sufficient polynomial
witness. This is only one direction; it does not specialize a generic minor. -/
theorem m3NormalRankAtLeastTwo_of_minor {k : Type*} [Field k]
    {L : Submodule k (Matrix (Fin 3) (Fin 3) k)}
    (F : Matrix (Fin 3) (Fin 3) k) (hF : F ∈ L)
    (i j p q : Fin 3) (h : F i p * F j q - F i q * F j p ≠ 0) :
    M3NormalRankAtLeastTwo L := by
  refine ⟨F, hF, 0, L.zero_mem, i, j, p, q, ?_⟩
  simpa only [m3NormalPencil, Matrix.zero_apply, Polynomial.C_0, mul_zero,
    add_zero, ← map_mul, ← map_sub, ne_eq, Polynomial.C_eq_zero] using h

/-- Honest bilinear algorithms for an arbitrary first-input subspace. This
extends the existing hyperplane definition without choosing coordinates on S. -/
def M3SubspaceRankLE {k : Type*} [Field k]
    (S : Submodule k (Matrix (Fin 3) (Fin 3) k)) (r : ℕ) : Prop :=
  ∃ (α : Fin r → S →ₗ[k] k)
    (β : Fin r → Matrix (Fin 3) (Fin 3) k →ₗ[k] k)
    (C : Fin r → Matrix (Fin 3) (Fin 3) k),
    ∀ A B i l, (A.1 * B) i l = ∑ s, α s A * β s B * C s i l

/-- The old hyperplane predicate is literally the kernel case. -/
theorem m3SubspaceRankLE_ker_iff {k : Type*} [Field k]
    (φ : Matrix (Fin 3) (Fin 3) k →ₗ[k] k) (r : ℕ) :
    M3SubspaceRankLE (LinearMap.ker φ) r ↔ M3HyperplaneRankLE φ r := Iff.rfl

/-- Zero padding makes length r mean rank AT MOST r. -/
theorem M3SubspaceRankLE.mono {k : Type*} [Field k]
    {S : Submodule k (Matrix (Fin 3) (Fin 3) k)} {r r' : ℕ}
    (h : M3SubspaceRankLE S r) (hrr' : r ≤ r') : M3SubspaceRankLE S r' := by
  obtain ⟨α, β, C, hmul⟩ := h
  have key : M3SubspaceRankLE S (r + (r' - r)) := by
    refine ⟨Fin.append α 0, Fin.append β 0, Fin.append C 0, ?_⟩
    intro A B i l
    simpa [Fin.sum_univ_add, Fin.append_left, Fin.append_right] using hmul A B i l
  rwa [show r + (r' - r) = r' by omega] at key

/-- Algorithms restrict along literal inclusions of first-input spaces. -/
theorem M3SubspaceRankLE.of_le {k : Type*} [Field k]
    {S T : Submodule k (Matrix (Fin 3) (Fin 3) k)} {r : ℕ}
    (h : M3SubspaceRankLE T r) (hST : S ≤ T) : M3SubspaceRankLE S r := by
  obtain ⟨α, β, C, hmul⟩ := h
  exact ⟨fun s => (α s).comp (Submodule.inclusion hST), β, C,
    fun A B i l => hmul (Submodule.inclusion hST A) B i l⟩

/-- Generalizing the existing hyperplane fitting-pencil bridge to the actual
subspace S loses no information: a factorization of this repeated-block pencil
is equivalent to an honest algorithm. The factors retain their types (linear
forms on S and M₃, and output matrices); they are not arbitrary pointwise
rank-one decompositions. The repeated-block rank and determinant remain those
proved in `M3FittingPencil`, but neither identity excludes 17 factors. -/
theorem m3SubspaceRankLE_iff_fittingPencil {k : Type*} [Field k]
    (S : Submodule k (Matrix (Fin 3) (Fin 3) k)) (r : ℕ) :
    M3SubspaceRankLE S r ↔
      ∃ (α : Fin r → S →ₗ[k] k)
        (β : Fin r → Matrix (Fin 3) (Fin 3) k →ₗ[k] k)
        (C : Fin r → Matrix (Fin 3) (Fin 3) k),
        ∀ A : S, repeatedBlock (n := 3) A.1 =
          ∑ s, α s A • Matrix.vecMulVec (m3OutputVec (C s))
            (m3FunctionalVec (β s)) := by
  classical
  constructor
  · rintro ⟨α, β, C, hmul⟩
    refine ⟨α, β, C, ?_⟩
    intro A
    ext il jl
    have he := hmul A (squareMatrixUnit jl.1 jl.2) il.1 il.2
    have hentry :
        (A.1 * (squareMatrixUnit jl.1 jl.2 : Matrix (Fin 3) (Fin 3) k))
            il.1 il.2 =
          if il.2 = jl.2 then A.1 il.1 jl.1 else 0 := by
      by_cases hcolumn : il.2 = jl.2 <;>
        simp [Matrix.mul_apply, squareMatrixUnit, hcolumn]
    rw [hentry] at he
    simpa only [repeatedBlock, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, m3OutputVec, m3FunctionalVec, smul_eq_mul,
      mul_comm, mul_left_comm, mul_assoc] using he
  · rintro ⟨α, β, C, hfit⟩
    refine ⟨α, β, C, ?_⟩
    intro A B i l
    have he := congrArg (fun M => M.mulVec (m3OutputVec B) (i, l)) (hfit A)
    rw [repeatedBlock_mulVec, Matrix.sum_mulVec] at he
    simp only [Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op] at he
    simp only [dotProduct, ← m3LinearMap_apply_eq_sum_functionalVec_mul] at he
    simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply, m3OutputVec,
      mul_comm, mul_left_comm, mul_assoc] using he

/-- Every S admits the schoolbook algorithm, so the new predicate is not an
inconsistent package of constraints. -/
theorem M3SubspaceRankLE.twentySeven {k : Type*} [Field k]
    (S : Submodule k (Matrix (Fin 3) (Fin 3) k)) : M3SubspaceRankLE S 27 := by
  have h : M3SubspaceRankLE (LinearMap.ker
      (0 : Matrix (Fin 3) (Fin 3) k →ₗ[k] k)) 27 :=
    M3HyperplaneRankLE.twentySeven 0
  exact h.of_le (by simp)

/-- The desired OPEN statement, for one arbitrary field parameter. Excluding
length 17 excludes every smaller length by zero padding. No proof is provided. -/
def M3CodimensionTwoLowerBound (k : Type*) [Field k] : Prop :=
  ∀ L : Submodule k (Matrix (Fin 3) (Fin 3) k),
    Module.finrank k L = 2 → M3NormalRankAtLeastTwo L →
      ¬ M3SubspaceRankLE (m3TraceAnnihilator L) 17

/-- Exact structural reformulation of the open target using the existing
repeated-block and vectorization conventions. Proving this nonfactorization
statement would discharge the restriction bound; the rank/determinant formulas
alone have not proved it. -/
theorem m3CodimensionTwoLowerBound_iff_no_fittingPencil (k : Type*) [Field k] :
    M3CodimensionTwoLowerBound k ↔
      ∀ L : Submodule k (Matrix (Fin 3) (Fin 3) k),
        Module.finrank k L = 2 → M3NormalRankAtLeastTwo L →
        ¬ ∃ (α : Fin 17 → m3TraceAnnihilator L →ₗ[k] k)
          (β : Fin 17 → Matrix (Fin 3) (Fin 3) k →ₗ[k] k)
          (C : Fin 17 → Matrix (Fin 3) (Fin 3) k),
          ∀ A : m3TraceAnnihilator L, repeatedBlock (n := 3) A.1 =
            ∑ s, α s A • Matrix.vecMulVec (m3OutputVec (C s))
              (m3FunctionalVec (β s)) := by
  simp only [M3CodimensionTwoLowerBound, m3SubspaceRankLE_iff_fittingPencil]

/-- A separate OPEN substitution/selection obligation: a hypothetical length-18
hyperplane algorithm must yield a length-17 algorithm on a trace annihilator
INSIDE that hyperplane, with a two-plane of normals of polynomial normal rank
at least two. The spanning-first-factors/bad-normal-rulings argument in the
issue has not been formalized. Mere restriction without killing a term does
not prove this assertion. This obligation does not assume the lower bound. -/
def M3HyperplaneToTwoPlaneReduction (k : Type*) [Field k] : Prop :=
  ∀ φ : Matrix (Fin 3) (Fin 3) k →ₗ[k] k, φ ≠ 0 →
    M3HyperplaneRankLE φ 18 →
    ∃ L : Submodule k (Matrix (Fin 3) (Fin 3) k),
      Module.finrank k L = 2 ∧ M3NormalRankAtLeastTwo L ∧
      m3TraceAnnihilator L ≤ LinearMap.ker φ ∧
      M3SubspaceRankLE (m3TraceAnnihilator L) 17

/-- CONDITIONAL rank >= 19 for each nonzero hyperplane restriction. Neither
argument of this theorem is supplied by this module. -/
theorem m3_hyperplane_lower_bound_of_codimension_two {k : Type*} [Field k]
    (bound : M3CodimensionTwoLowerBound k)
    (reduction : M3HyperplaneToTwoPlaneReduction k)
    (φ : Matrix (Fin 3) (Fin 3) k →ₗ[k] k) (hφ : φ ≠ 0) :
    ¬ M3HyperplaneRankLE φ 18 := by
  intro h
  obtain ⟨L, hL, hnormal, _hinclusion, halg⟩ := reduction φ hφ h
  exact bound L hL hnormal halg

/-- CONDITIONAL full rank >= 20. This uses the existing, proved one-term
substitution theorem with r = 18, AFTER the two unpaid obligations. -/
theorem m3_full_lower_bound_of_codimension_two {k : Type*} [Field k]
    (bound : M3CodimensionTwoLowerBound k)
    (reduction : M3HyperplaneToTwoPlaneReduction k) :
    ¬ RankLE (matMulTensor k 3 3 3) 19 := by
  intro h
  obtain ⟨φ, hφ, hrestricted⟩ :=
    m3_exists_hyperplane_rankLE_of_rankLE_succ (r := 18) h
  exact m3_hyperplane_lower_bound_of_codimension_two bound reduction φ hφ hrestricted

end BilinearComplexity
