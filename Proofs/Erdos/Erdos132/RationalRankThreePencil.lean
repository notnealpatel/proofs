module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace Erdos132.RationalRankThreePencil

/-- The rational outer-product difference associated to two displacements. -/
def collision (u v : Fin 3 → ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  fun i j => u i * u j - v i * v j

example : collision ![1, 0, 0] ![0, 1, 0] = !![1, 0, 0; 0, -1, 0; 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [collision]

/-- Independent rational displacement columns have a nonzero two-by-two minor. -/
theorem exists_minor_ne_zero (u v : Fin 3 → ℚ)
    (h : LinearIndependent ℚ ![u, v]) :
    ∃ i j, u i * v j - u j * v i ≠ 0 := by
  by_contra hn
  push Not at hn
  have hu : u ≠ 0 := h.ne_zero 0
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra hh
    push Not at hh
    exact hu (funext hh)
  have heq : v i • u = u i • v := by
    ext j
    have hm := hn i j
    change v i * u j = u i * v j
    linarith
  have hz := h.eq_zero_of_pair' heq
  exact hi hz.2

/-- The image of a nontrivial collision is exactly the plane of its two independent
rational displacement columns. -/
theorem collision_range (u v : Fin 3 → ℚ)
    (h : LinearIndependent ℚ ![u, v]) :
    LinearMap.range (collision u v).mulVecLin = Submodule.span ℚ {u, v} := by
  obtain ⟨i, j, hij⟩ := exists_minor_ne_zero u v h
  let W := LinearMap.range (collision u v).mulVecLin
  have hcol (k : Fin 3) : (fun l => u l * u k - v l * v k) ∈ W := by
    refine ⟨Pi.single k 1, ?_⟩
    change Matrix.mulVec (collision u v) (Pi.single k 1) = _
    rw [Matrix.mulVec_single]
    simp only [show MulOpposite.op (1 : ℚ) = 1 from rfl, one_smul]
    rfl
  have hu : u ∈ W := by
    have hm := W.sub_mem (W.smul_mem (v j) (hcol i)) (W.smul_mem (v i) (hcol j))
    have heq : v j • (fun l => u l * u i - v l * v i) -
        v i • (fun l => u l * u j - v l * v j) =
        (u i * v j - u j * v i) • u := by
      ext l
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [heq] at hm
    have hinv := W.smul_mem (u i * v j - u j * v i)⁻¹ hm
    simpa [smul_smul, hij] using hinv
  have hv : v ∈ W := by
    have hm := W.sub_mem (W.smul_mem (u j) (hcol i)) (W.smul_mem (u i) (hcol j))
    have heq : u j • (fun l => u l * u i - v l * v i) -
        u i • (fun l => u l * u j - v l * v j) =
        (u i * v j - u j * v i) • v := by
      ext l
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [heq] at hm
    have hinv := W.smul_mem (u i * v j - u j * v i)⁻¹ hm
    simpa [smul_smul, hij] using hinv
  apply le_antisymm
  · rintro w ⟨x, rfl⟩
    have heq : (collision u v).mulVecLin x =
        (∑ k, u k * x k) • u - (∑ k, v k * x k) • v := by
      ext l
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, collision,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib]
      simp only [Fin.sum_univ_three]
      ring
    rw [heq]
    exact Submodule.sub_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · apply Submodule.span_le.mpr
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · exact hu
    · exact hv

example : LinearIndependent ℚ ![(![1, 0, 0] : Fin 3 → ℚ), ![0, 1, 0]] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  constructor
  · have hh := congrFun h 0
    simpa using hh
  · have hh := congrFun h 1
    simpa using hh

/-- An independent collision has matrix rank exactly two. -/
theorem collision_rank (u v : Fin 3 → ℚ)
    (h : LinearIndependent ℚ ![u, v]) : (collision u v).rank = 2 := by
  rw [Matrix.rank, collision_range u v h]
  have hrange : Set.range ![u, v] = ({u, v} : Set (Fin 3 → ℚ)) := by
    ext w
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rw [← hrange]
  exact finrank_span_eq_card h

/-- Every three-dimensional outer-product difference is singular, even at
zero or dependent displacements. -/
theorem collision_det (u v : Fin 3 → ℚ) : (collision u v).det = 0 := by
  rw [Matrix.det_fin_three]
  simp only [collision]
  ring

/-- Each principal two-by-two collision minor is the negative square of the
corresponding displacement minor. -/
theorem collision_principal_minor (u v : Fin 3 → ℚ) (i j : Fin 3) :
    collision u v i i * collision u v j j - collision u v i j ^ 2 =
      -(u i * v j - u j * v i) ^ 2 := by
  simp only [collision]
  ring

/-- Some principal two-by-two minor of an independent collision is negative. -/
theorem collision_exists_negative_minor (u v : Fin 3 → ℚ)
    (h : LinearIndependent ℚ ![u, v]) :
    ∃ i j, collision u v i i * collision u v j j - collision u v i j ^ 2 < 0 := by
  obtain ⟨i, j, hij⟩ := exists_minor_ne_zero u v h
  refine ⟨i, j, ?_⟩
  rw [collision_principal_minor]
  exact neg_neg_of_pos (sq_pos_of_ne_zero hij)

/-- Applying a rational displacement map transforms the collision by congruence,
not by similarity. -/
theorem collision_congruence (R : Matrix (Fin 3) (Fin 3) ℚ) (u v : Fin 3 → ℚ) :
    collision (R.mulVec u) (R.mulVec v) = R * collision u v * R.transpose := by
  ext i j
  simp only [collision, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_three]
  ring

/-- The adapted sparse two-generator pencil. The generators occur at (1,0)
and (0,1). -/
def pencil (a b c d e f s t : ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  !![s*a+t*d, s*b, t*e; s*b, s*c, 0; t*e, 0, t*f]

example : pencil 1 2 3 4 5 6 1 0 = !![1, 2, 0; 2, 3, 0; 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [pencil]

example : pencil 1 2 3 4 5 6 0 1 = !![4, 0, 5; 0, 0, 0; 5, 0, 6] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [pencil]

/-- The adapted pencil is the linear combination of its two generators. -/
theorem pencil_eq_linear_combination (a b c d e f s t : ℚ) :
    pencil a b c d e f s t =
      s • pencil a b c d e f 1 0 + t • pencil a b c d e f 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pencil]

/-- Determinant of the entire adapted pencil, including all degenerate branches. -/
theorem pencil_det (a b c d e f s t : ℚ) :
    (pencil a b c d e f s t).det =
      s * t * (s * f * (a*c-b^2) + t * c * (d*f-e^2)) := by
  rw [Matrix.det_fin_three]
  change (s*a+t*d)*(s*c)*(t*f) - (s*a+t*d)*0*0 -
      (s*b)*(s*b)*(t*f) + (s*b)*0*(t*e) + (t*e)*(s*b)*0 -
      (t*e)*(s*c)*(t*e) = _
  ring

/-- In the mixed branch c=0, nonzero f and the actual negative first collision
minor force every singular pencil member onto a generator parameter line. -/
theorem mixed_left_parameter_lines (a b d e f s t : ℚ)
    (hfirst : a*0-b^2 < 0) (hf : f ≠ 0)
    (hsing : (pencil a b 0 d e f s t).det = 0) : s = 0 ∨ t = 0 := by
  rw [pencil_det] at hsing
  have hb : b ≠ 0 := by
    intro hb
    simp [hb] at hfirst
  have hfac : -(s * t * s * f * b * b) = 0 := by
    calc
      -(s * t * s * f * b * b) =
          s * t * (s * f * (a*0-b^2) + t * 0 * (d*f-e^2)) := by ring
      _ = 0 := hsing
  rcases mul_eq_zero.mp (neg_eq_zero.mp hfac) with hzero | hzero
  · rcases mul_eq_zero.mp hzero with hzero | hzero
    · rcases mul_eq_zero.mp hzero with hzero | hzero
      · rcases mul_eq_zero.mp hzero with hzero | hzero
        · exact mul_eq_zero.mp hzero
        · exact Or.inl hzero
      · exact False.elim (hf hzero)
    · exact False.elim (hb hzero)
  · exact False.elim (hb hzero)

/-- The symmetric mixed branch has the same two singular parameter lines. -/
theorem mixed_right_parameter_lines (a b c d e s t : ℚ)
    (hsecond : d*0-e^2 < 0) (hc : c ≠ 0)
    (hsing : (pencil a b c d e 0 s t).det = 0) : s = 0 ∨ t = 0 := by
  have he : e ≠ 0 := by
    intro he
    simp [he] at hsecond
  rw [pencil_det] at hsing
  have hprod : s * t * t * c * e * e = 0 := by nlinarith [hsing]
  rcases mul_eq_zero.mp hprod with hzero | hzero
  · rcases mul_eq_zero.mp hzero with hzero | hzero
    · rcases mul_eq_zero.mp hzero with hzero | hzero
      · rcases mul_eq_zero.mp hzero with hzero | hzero
        · exact mul_eq_zero.mp hzero
        · exact Or.inr hzero
      · exact False.elim (hc hzero)
    · exact False.elim (he hzero)
  · exact False.elim (he hzero)

/-- The upper-triangular displacement congruence map used in each pencil branch. -/
def triangularMap (x y z w : ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1, x, y; 0, z, 0; 0, 0, w]

example : triangularMap 0 0 1 1 = 1 := by decide

/-- This congruence map is invertible exactly when its two scale factors are nonzero. -/
theorem triangularMap_det (x y z w : ℚ) : (triangularMap x y z w).det = z*w := by
  rw [Matrix.det_fin_three]
  change 1*z*w - 1*0*0 - x*0*w + x*0*0 + y*0*0 - y*z*0 = _
  ring

/-- Explicit congruence of the whole pencil by one upper-triangular displacement map. -/
theorem triangularMap_congruence (a b c d e f s t x y z w : ℚ) :
    triangularMap x y z w * pencil a b c d e f s t *
      (triangularMap x y z w).transpose =
    !![s*(a+2*b*x+c*x^2)+t*(d+2*e*y+f*y^2), s*z*(b+c*x), t*w*(e+f*y);
       s*z*(b+c*x), s*c*z^2, 0;
       t*w*(e+f*y), 0, t*f*w^2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [triangularMap, pencil, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.cons_val_two] <;> ring

/-- The common-factor branch is one fixed rational congruence to the pencil
with only the first row and column nonzero. -/
theorem common_factor_congruence (a b d e s t : ℚ) (hb : b ≠ 0) (he : e ≠ 0) :
    triangularMap (-(a/(2*b))) (-(d/(2*e))) (1/b) (1/e) *
      pencil a b 0 d e 0 s t *
      (triangularMap (-(a/(2*b))) (-(d/(2*e))) (1/b) (1/e)).transpose =
      !![0, s, t; s, 0, 0; t, 0, 0] := by
  rw [triangularMap_congruence]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num <;> field_simp [hb, he] <;> norm_num

/-- When both lower diagonal entries are nonzero, one fixed inverse-transpose
congruence diagonalizes every member of the pencil. -/
theorem diagonal_congruence (a b c d e f s t : ℚ) (hc : c ≠ 0) (hf : f ≠ 0) :
    triangularMap (-(b/c)) (-(e/f)) 1 1 * pencil a b c d e f s t *
      (triangularMap (-(b/c)) (-(e/f)) 1 1).transpose =
      Matrix.diagonal ![s*((a*c-b^2)/c)+t*((d*f-e^2)/f), s*c, t*f] := by
  rw [triangularMap_congruence]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.diagonal] <;> field_simp [hc, hf] <;> norm_num <;> ring

/-- The left mixed branch has one hyperbolic generator and one separated diagonal
generator under the same rational congruence. -/
theorem mixed_left_congruence (a b d e f s t : ℚ) (hb : b ≠ 0) (hf : f ≠ 0) :
    triangularMap (-(a/(2*b))) (-(e/f)) 1 1 * pencil a b 0 d e f s t *
      (triangularMap (-(a/(2*b))) (-(e/f)) 1 1).transpose =
      !![t*((d*f-e^2)/f), s*b, 0; s*b, 0, 0; 0, 0, t*f] := by
  rw [triangularMap_congruence]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num <;> field_simp [hb, hf] <;> ring_nf <;> simp

/-- The right mixed branch is the symmetric counterpart, without omitting the
case where the first lower diagonal entry is nonzero. -/
theorem mixed_right_congruence (a b c d e s t : ℚ) (hc : c ≠ 0) (he : e ≠ 0) :
    triangularMap (-(b/c)) (-(d/(2*e))) 1 1 * pencil a b c d e 0 s t *
      (triangularMap (-(b/c)) (-(d/(2*e))) 1 1).transpose =
      !![s*((a*c-b^2)/c), 0, t*e; 0, s*c, 0; t*e, 0, 0] := by
  rw [triangularMap_congruence]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num <;> field_simp [hc, he] <;> ring_nf <;> simp

/-- Polynomial substitutions act on displacement columns by inverse transpose.
This identity makes the direction explicit. -/
theorem collision_inverse_transpose (T : Matrix (Fin 3) (Fin 3) ℚ)
    (_hT : T.det ≠ 0) (u v : Fin 3 → ℚ) :
    collision ((T.transpose)⁻¹.mulVec u) ((T.transpose)⁻¹.mulVec v) =
      (T.transpose)⁻¹ * collision u v * T⁻¹ := by
  rw [collision_congruence, ← Matrix.transpose_nonsing_inv,
    Matrix.transpose_transpose]

end Erdos132.RationalRankThreePencil
