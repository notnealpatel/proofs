module

public import Erdos.Erdos132.RationalRankThreePencil
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Group.Rat
public import Mathlib.Tactic.Abel

public section

set_option autoImplicit false

namespace Erdos132.RationalRankThreePencil

/-- A rational covector annihilating two planes whose sum is the whole space is zero. -/
theorem eq_zero_of_annihilates_planes (u v w z n : Fin 3 → ℚ)
    (hspan : Submodule.span ℚ {u, v} ⊔ Submodule.span ℚ {w, z} = ⊤)
    (hu : dotProduct n u = 0) (hv : dotProduct n v = 0)
    (hw : dotProduct n w = 0) (hz : dotProduct n z = 0) : n = 0 := by
  let L : (Fin 3 → ℚ) →ₗ[ℚ] ℚ := dotProductBilin ℚ ℚ n
  have hleft : Submodule.span ℚ {u, v} ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact hu
    · exact Set.mem_singleton_iff.mp hx ▸ hv
  have hright : Submodule.span ℚ {w, z} ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact hw
    · exact Set.mem_singleton_iff.mp hx ▸ hz
  have htop : (⊤ : Submodule ℚ (Fin 3 → ℚ)) ≤ LinearMap.ker L := by
    rw [← hspan]
    exact sup_le hleft hright
  exact dotProduct_self_eq_zero.mp (htop (Submodule.mem_top : n ∈ ⊤))

/-- Normals to independent displacement planes are independent when the planes span
rational three-space. This constructs the two adapted coordinate covectors. -/
theorem independent_plane_normals (u v w z : Fin 3 → ℚ)
    (huv : LinearIndependent ℚ ![u, v]) (hwz : LinearIndependent ℚ ![w, z])
    (hspan : Submodule.span ℚ {u, v} ⊔ Submodule.span ℚ {w, z} = ⊤) :
    LinearIndependent ℚ ![crossProduct u v, crossProduct w z] := by
  have hn1 : crossProduct u v ≠ 0 := crossProduct_ne_zero_iff_linearIndependent.mpr huv
  have hn2 : crossProduct w z ≠ 0 := crossProduct_ne_zero_iff_linearIndependent.mpr hwz
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have hb : b = 0 := by
    by_contra hb
    have hnu : dotProduct (crossProduct w z) u = 0 := by
      have heq := congrArg (fun x => dotProduct x u) hab
      have hzero : b * dotProduct (crossProduct w z) u = 0 := by
        simpa [add_dotProduct, smul_dotProduct, dotProduct_comm] using heq
      exact (mul_eq_zero.mp hzero).resolve_left hb
    have hnv : dotProduct (crossProduct w z) v = 0 := by
      have heq := congrArg (fun x => dotProduct x v) hab
      have hzero : b * dotProduct (crossProduct w z) v = 0 := by
        simpa [add_dotProduct, smul_dotProduct, dotProduct_comm] using heq
      exact (mul_eq_zero.mp hzero).resolve_left hb
    apply hn2
    apply eq_zero_of_annihilates_planes u v w z _ hspan hnu hnv
    · rw [dotProduct_comm, dot_self_cross]
    · rw [dotProduct_comm, dot_cross_self]
  have ha : a = 0 := by
    have hzero : a • crossProduct u v = 0 := by simpa [hb] using hab
    exact (smul_eq_zero.mp hzero).resolve_right hn1
  exact ⟨ha, hb⟩

/-- Two spanning independent displacement planes admit a rational invertible
coordinate map sending the first plane to coordinate 2 zero and the second to
coordinate 1 zero. The map acts on displacement columns, hence by congruence on
collision matrices. -/
theorem exists_adapted_displacement_map (u v w z : Fin 3 → ℚ)
    (huv : LinearIndependent ℚ ![u, v]) (hwz : LinearIndependent ℚ ![w, z])
    (hspan : Submodule.span ℚ {u, v} ⊔ Submodule.span ℚ {w, z} = ⊤) :
    ∃ R : Matrix (Fin 3) (Fin 3) ℚ, R.det ≠ 0 ∧
      R.mulVec u 2 = 0 ∧ R.mulVec v 2 = 0 ∧
      R.mulVec w 1 = 0 ∧ R.mulVec z 1 = 0 := by
  let n₁ := crossProduct u v
  let n₂ := crossProduct w z
  let R : Matrix (Fin 3) (Fin 3) ℚ := ![crossProduct n₂ n₁, n₂, n₁]
  have hn : LinearIndependent ℚ ![n₂, n₁] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have hn12 := independent_plane_normals u v w z huv hwz hspan
    have heq : b • n₁ + a • n₂ = 0 := by rw [add_comm]; exact hab
    obtain ⟨hb, ha⟩ := LinearIndependent.pair_iff.mp hn12 b a heq
    exact ⟨ha, hb⟩
  have hcross : crossProduct n₂ n₁ ≠ 0 :=
    crossProduct_ne_zero_iff_linearIndependent.mpr hn
  have hdet : R.det ≠ 0 := by
    rw [show R.det = dotProduct (crossProduct n₂ n₁) (crossProduct n₂ n₁) from
      (triple_product_eq_det _ _ _).symm]
    exact fun hh => hcross (dotProduct_self_eq_zero.mp hh)
  refine ⟨R, hdet, ?_, ?_, ?_, ?_⟩
  · change dotProduct (crossProduct u v) u = 0
    rw [dotProduct_comm, dot_self_cross]
  · change dotProduct (crossProduct u v) v = 0
    rw [dotProduct_comm, dot_cross_self]
  · change dotProduct (crossProduct w z) w = 0
    rw [dotProduct_comm, dot_self_cross]
  · change dotProduct (crossProduct w z) z = 0
    rw [dotProduct_comm, dot_cross_self]

example : LinearIndependent ℚ ![(![1, 0, 0] : Fin 3 → ℚ), ![0, 1, 0]] ∧
    LinearIndependent ℚ ![(![1, 0, 0] : Fin 3 → ℚ), ![0, 0, 1]] ∧
    Submodule.span ℚ {(![1, 0, 0] : Fin 3 → ℚ), ![0, 1, 0]} ⊔
      Submodule.span ℚ {(![1, 0, 0] : Fin 3 → ℚ), ![0, 0, 1]} = ⊤ := by
  constructor
  · rw [LinearIndependent.pair_iff]
    intro a b hab
    exact ⟨by simpa using congrFun hab 0, by simpa using congrFun hab 1⟩
  constructor
  · rw [LinearIndependent.pair_iff]
    intro a b hab
    exact ⟨by simpa using congrFun hab 0, by simpa using congrFun hab 2⟩
  apply top_unique
  intro x hx
  have hx0 : x 0 • (![1, 0, 0] : Fin 3 → ℚ) ∈
      Submodule.span ℚ {(![1, 0, 0] : Fin 3 → ℚ), ![0, 1, 0]} :=
    Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have hx1 : x 1 • (![0, 1, 0] : Fin 3 → ℚ) ∈
      Submodule.span ℚ {(![1, 0, 0] : Fin 3 → ℚ), ![0, 1, 0]} :=
    Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have hx2 : x 2 • (![0, 0, 1] : Fin 3 → ℚ) ∈
      Submodule.span ℚ {(![1, 0, 0] : Fin 3 → ℚ), ![0, 0, 1]} :=
    Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have hex : x = x 0 • ![1, 0, 0] + x 1 • ![0, 1, 0] + x 2 • ![0, 0, 1] := by
    ext i; fin_cases i <;> simp
  rw [hex]
  exact Submodule.add_mem _
    (Submodule.mem_sup_left (Submodule.add_mem _ hx0 hx1)) (Submodule.mem_sup_right hx2)

/-- An invertible rational displacement map preserves independence of a pair. -/
theorem independent_mulVec (R : Matrix (Fin 3) (Fin 3) ℚ) (hR : R.det ≠ 0)
    (u v : Fin 3 → ℚ) (h : LinearIndependent ℚ ![u, v]) :
    LinearIndependent ℚ ![R.mulVec u, R.mulVec v] := by
  have hinj : Function.Injective R.mulVec := Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det R).mpr (isUnit_iff_ne_zero.mpr hR))
  rw [LinearIndependent.pair_iff] at h ⊢
  intro a b hab
  apply h a b
  apply hinj
  simpa only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_zero] using hab

/-- For an actual independent collision in the first coordinate plane, its
nonzero two-dimensional minor is negative. -/
theorem negative_minor_of_third_zero (u v : Fin 3 → ℚ)
    (h : LinearIndependent ℚ ![u, v]) (hu : u 2 = 0) (hv : v 2 = 0) :
    collision u v 0 0 * collision u v 1 1 - collision u v 0 1 ^ 2 < 0 := by
  have hm : u 0 * v 1 - u 1 * v 0 ≠ 0 := by
    intro hzero
    apply crossProduct_ne_zero_iff_linearIndependent.mpr h
    ext i
    fin_cases i <;> simp [cross_apply, hu, hv, hzero]
  rw [collision_principal_minor]
  exact neg_neg_of_pos (sq_pos_of_ne_zero hm)

/-- For an actual independent collision in the other coordinate plane, its
nonzero two-dimensional minor is negative. -/
theorem negative_minor_of_second_zero (u v : Fin 3 → ℚ)
    (h : LinearIndependent ℚ ![u, v]) (hu : u 1 = 0) (hv : v 1 = 0) :
    collision u v 0 0 * collision u v 2 2 - collision u v 0 2 ^ 2 < 0 := by
  have hm : u 0 * v 2 - u 2 * v 0 ≠ 0 := by
    intro hzero
    apply crossProduct_ne_zero_iff_linearIndependent.mpr h
    ext i
    fin_cases i <;> simp [cross_apply, hu, hv] <;> linarith
  rw [collision_principal_minor]
  exact neg_neg_of_pos (sq_pos_of_ne_zero hm)

/-- Two actual independent collision pairs with spanning image planes admit one
rational congruence to the adapted sparse generators. Both adapted minors are
strictly negative, proved from the actual displacement columns, not assumed. -/
theorem exists_adapted_collision_generators (u v w z : Fin 3 → ℚ)
    (huv : LinearIndependent ℚ ![u, v]) (hwz : LinearIndependent ℚ ![w, z])
    (hspan : Submodule.span ℚ {u, v} ⊔ Submodule.span ℚ {w, z} = ⊤) :
    ∃ (R : Matrix (Fin 3) (Fin 3) ℚ) (a b c d e f : ℚ),
      R.det ≠ 0 ∧ a*c-b^2 < 0 ∧ d*f-e^2 < 0 ∧
      R * collision u v * R.transpose = pencil a b c d e f 1 0 ∧
      R * collision w z * R.transpose = pencil a b c d e f 0 1 := by
  obtain ⟨R, hR, hu, hv, hw, hz⟩ := exists_adapted_displacement_map u v w z huv hwz hspan
  let U := R.mulVec u
  let V := R.mulVec v
  let W := R.mulVec w
  let Z := R.mulVec z
  let a := collision U V 0 0
  let b := collision U V 0 1
  let c := collision U V 1 1
  let d := collision W Z 0 0
  let e := collision W Z 0 2
  let f := collision W Z 2 2
  refine ⟨R, a, b, c, d, e, f, hR, ?_, ?_, ?_, ?_⟩
  · exact negative_minor_of_third_zero U V (independent_mulVec R hR u v huv) hu hv
  · exact negative_minor_of_second_zero W Z (independent_mulVec R hR w z hwz) hw hz
  · rw [← collision_congruence]
    ext i j
    fin_cases i <;> fin_cases j <;>
      dsimp [a, b, c, d, e, f, U, V, W, Z, pencil, collision]
    all_goals ring_nf
    all_goals simp [hu, hv]
  · rw [← collision_congruence]
    ext i j
    fin_cases i <;> fin_cases j <;>
      dsimp [a, b, c, d, e, f, U, V, W, Z, pencil, collision]
    all_goals ring_nf
    all_goals simp [hw, hz]

/-- A zero row forces the corresponding coordinate of every vector in a matrix
image to vanish. -/
theorem coordinate_zero_of_mem_range (M : Matrix (Fin 3) (Fin 3) ℚ)
    (k : Fin 3) (hrow : ∀ j, M k j = 0) (q : Fin 3 → ℚ)
    (hq : q ∈ LinearMap.range M.mulVecLin) : q k = 0 := by
  obtain ⟨r, hr⟩ := hq
  rw [← hr]
  simp [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hrow]

/-- For an independent collision pair, a zero matrix row forces both actual
columns into the corresponding coordinate plane. -/
theorem collision_columns_coordinate_zero (u v : Fin 3 → ℚ)
    (h : LinearIndependent ℚ ![u, v]) (k : Fin 3)
    (hrow : ∀ j, collision u v k j = 0) : u k = 0 ∧ v k = 0 := by
  have hu : u ∈ LinearMap.range (collision u v).mulVecLin := by
    rw [collision_range u v h]
    exact Submodule.subset_span (by simp)
  have hv : v ∈ LinearMap.range (collision u v).mulVecLin := by
    rw [collision_range u v h]
    exact Submodule.subset_span (by simp)
  exact ⟨coordinate_zero_of_mem_range _ k hrow u hu,
    coordinate_zero_of_mem_range _ k hrow v hv⟩

/-- In the left mixed branch every actual independent collision lies on a
single generator line, so both displacement columns lie in one generator plane. -/
theorem mixed_left_collision_planes (a b d e f : ℚ)
    (hfirst : a*0-b^2 < 0) (hf : f ≠ 0) (u v : Fin 3 → ℚ)
    (huv : LinearIndependent ℚ ![u, v])
    (hmem : ∃ s t, collision u v = pencil a b 0 d e f s t) :
    (u 2 = 0 ∧ v 2 = 0) ∨ (u 1 = 0 ∧ v 1 = 0) := by
  obtain ⟨s, t, heq⟩ := hmem
  have hsing : (pencil a b 0 d e f s t).det = 0 := by
    rw [← heq, collision_det]
  rcases mixed_left_parameter_lines a b d e f s t hfirst hf hsing with hs | ht
  · right
    apply collision_columns_coordinate_zero u v huv 1
    intro j
    rw [heq, hs]
    fin_cases j <;> simp [pencil]
  · left
    apply collision_columns_coordinate_zero u v huv 2
    intro j
    rw [heq, ht]
    fin_cases j <;> simp [pencil, Matrix.cons_val_two]

/-- The symmetric mixed branch also confines every independent collision to
one of the two actual generator planes. -/
theorem mixed_right_collision_planes (a b c d e : ℚ)
    (hsecond : d*0-e^2 < 0) (hc : c ≠ 0) (u v : Fin 3 → ℚ)
    (huv : LinearIndependent ℚ ![u, v])
    (hmem : ∃ s t, collision u v = pencil a b c d e 0 s t) :
    (u 2 = 0 ∧ v 2 = 0) ∨ (u 1 = 0 ∧ v 1 = 0) := by
  obtain ⟨s, t, heq⟩ := hmem
  have hsing : (pencil a b c d e 0 s t).det = 0 := by
    rw [← heq, collision_det]
  rcases mixed_right_parameter_lines a b c d e s t hsecond hc hsing with hs | ht
  · right
    apply collision_columns_coordinate_zero u v huv 1
    intro j
    rw [heq, hs]
    fin_cases j <;> simp [pencil]
  · left
    apply collision_columns_coordinate_zero u v huv 2
    intro j
    rw [heq, ht]
    fin_cases j <;> simp [pencil, Matrix.cons_val_two]

/-- Exhaustive classification of an adapted actual-collision pencil: It has a
fixed rational common-factor congruence, a fixed rational diagonal congruence,
or every independent collision in it lies in one of its two generator planes.
The two mixed degeneracies are included separately in the proof. -/
theorem adapted_pencil_classification (a b c d e f : ℚ)
    (hfirst : a*c-b^2 < 0) (hsecond : d*f-e^2 < 0) :
    (∃ T : Matrix (Fin 3) (Fin 3) ℚ, T.det ≠ 0 ∧
      ∀ s t, T * pencil a b c d e f s t * T.transpose =
        !![0, s, t; s, 0, 0; t, 0, 0]) ∨
    (∃ T : Matrix (Fin 3) (Fin 3) ℚ, T.det ≠ 0 ∧
      ∀ s t, ∃ g : Fin 3 → ℚ,
        T * pencil a b c d e f s t * T.transpose = Matrix.diagonal g) ∨
    (∀ u v : Fin 3 → ℚ, LinearIndependent ℚ ![u, v] →
      (∃ s t, collision u v = pencil a b c d e f s t) →
      (u 2 = 0 ∧ v 2 = 0) ∨ (u 1 = 0 ∧ v 1 = 0)) := by
  by_cases hc : c = 0
  · by_cases hf : f = 0
    · left
      have hb : b ≠ 0 := by intro hb; simp [hc, hb] at hfirst
      have he : e ≠ 0 := by intro he; simp [hf, he] at hsecond
      refine ⟨triangularMap (-(a/(2*b))) (-(d/(2*e))) (1/b) (1/e), ?_, ?_⟩
      · rw [triangularMap_det]
        exact mul_ne_zero (div_ne_zero one_ne_zero hb) (div_ne_zero one_ne_zero he)
      · intro s t
        simpa only [hc, hf] using common_factor_congruence a b d e s t hb he
    · right; right
      subst c
      exact mixed_left_collision_planes a b d e f hfirst hf
  · by_cases hf : f = 0
    · right; right
      subst f
      exact mixed_right_collision_planes a b c d e hsecond hc
    · right; left
      refine ⟨triangularMap (-(b/c)) (-(e/f)) 1 1, ?_, ?_⟩
      · rw [triangularMap_det]
        norm_num
      · intro s t
        exact ⟨_, diagonal_congruence a b c d e f s t hc hf⟩

/-- Equal nonzero physical norms and exclusion of identical and antipodal
rational vectors force rational linear independence under an injective map. -/
theorem independent_of_equal_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℚ E]
    (B : (Fin 3 → ℚ) →ₗ[ℚ] E) (hB : Function.Injective B)
    (u v : Fin 3 → ℚ) (hu : u ≠ 0) (hnorm : ‖B u‖ = ‖B v‖)
    (hne : v ≠ u) (hneg : v ≠ -u) : LinearIndependent ℚ ![u, v] := by
  rw [LinearIndependent.pair_iff' hu]
  intro a ha
  have hBu : B u ≠ 0 := by
    intro hz
    exact hu (hB (by simpa only [map_zero] using hz))
  have hnormu : ‖B u‖ ≠ 0 := norm_ne_zero_iff.mpr hBu
  have heq : ‖a‖ * ‖B u‖ = 1 * ‖B u‖ := by
    rw [← norm_smul, ← map_smul, ha, one_mul, hnorm]
  have haone : ‖a‖ = 1 := mul_right_cancel₀ hnormu heq
  have habs : |(a : ℝ)| = 1 := by
    rw [← Real.norm_eq_abs, Rat.norm_cast_real]
    exact haone
  rcases (abs_eq (show (0:ℝ) ≤ 1 by norm_num)).mp habs with hap | han
  · have hap' : a = 1 := by exact_mod_cast hap
    apply hne
    rw [← ha, hap', one_smul]
  · have han' : a = -1 := by exact_mod_cast han
    apply hneg
    rw [← ha, han', neg_one_smul]

example : Function.Injective (LinearMap.id : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)) ∧
    (![1, 0, 0] : Fin 3 → ℚ) ≠ 0 ∧
    ‖(![1, 0, 0] : Fin 3 → ℚ)‖ = ‖(![0, 1, 0] : Fin 3 → ℚ)‖ ∧
    (![0, 1, 0] : Fin 3 → ℚ) ≠ ![1, 0, 0] ∧
    (![0, 1, 0] : Fin 3 → ℚ) ≠ -(![1, 0, 0] : Fin 3 → ℚ) := by
  refine ⟨Function.injective_id, ?_, ?_, ?_, ?_⟩
  · intro h; have h0 := congrFun h 0; norm_num at h0
  · have h0 : ‖(![1, 0, 0] : Fin 3 → ℚ)‖ = 1 := by
      apply le_antisymm
      · apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
        intro i; fin_cases i <;> norm_num
      · simpa using norm_le_pi_norm (![1, 0, 0] : Fin 3 → ℚ) 0
    have h1 : ‖(![0, 1, 0] : Fin 3 → ℚ)‖ = 1 := by
      apply le_antisymm
      · apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
        intro i; fin_cases i <;> norm_num
      · simpa using norm_le_pi_norm (![0, 1, 0] : Fin 3 → ℚ) 1
    exact h0.trans h1.symm
  · intro h; have h0 := congrFun h 0; norm_num at h0
  · intro h; have h0 := congrFun h 0; norm_num at h0


private theorem eq_endpoints (W : Submodule ℚ (Fin 3 → ℚ)) (a b c : Fin 3 → ℚ)
    (hab : a - b ∉ W)
    (hcb : c - b ∉ W → c - b = a - b ∨ c - b = -(a - b))
    (hac : a - c ∉ W → a - c = a - b ∨ a - c = -(a - b)) :
    c = a ∨ c = b := by
  have hd : a - b ≠ 0 := by intro h; exact hab (h ▸ W.zero_mem)
  by_cases hmem : c - b ∈ W
  · have hnot : a - c ∉ W := by
      intro h
      apply hab
      convert W.add_mem h hmem using 1 <;> abel
    rcases hac hnot with hpos | hneg
    · right
      exact sub_right_injective hpos
    · have htwo : (2 : ℚ) • (a - b) ∈ W := by
        convert hmem using 1
        ext i
        have hi := congrFun hneg i
        simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
        linarith
      exact (hab ((W.smul_mem_iff (by norm_num : (2 : ℚ) ≠ 0)).mp htwo)).elim
  · rcases hcb hmem with hpos | hneg
    · left
      exact sub_left_injective hpos
    · have hnot : a - c ∉ W := by
        intro h
        apply hab
        have heq : a - c = (2 : ℚ) • (a - b) := by
          ext i
          have hi := congrFun hneg i
          simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
          linarith
        rw [heq] at h
        exact (W.smul_mem_iff (by norm_num : (2 : ℚ) ≠ 0)).mp h
      rcases hac hnot with hpos | hneg'
      · right
        exact sub_right_injective hpos
      · apply False.elim
        apply hd
        ext i
        have hi := congrFun hneg i
        have hj := congrFun hneg' i
        simp only [Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at hi hj ⊢
        linarith

/-- If actual differences span rational three-space and every two differences
outside a subspace agree up to sign, that subspace is the whole space. -/
theorem span_eq_top_of_antipodal_outside (X : Finset (Fin 3 → ℚ)) (W : Submodule ℚ (Fin 3 → ℚ))
    (hfull : Submodule.span ℚ {u | ∃ a ∈ X, ∃ b ∈ X, u = a - b} = ⊤)
    (hout : ∀ a ∈ X, ∀ b ∈ X, a - b ∉ W →
      ∀ c ∈ X, ∀ d ∈ X, c - d ∉ W → c - d = a - b ∨ c - d = -(a - b)) :
    W = ⊤ := by
  classical
  by_contra hW
  have hex : ∃ a ∈ X, ∃ b ∈ X, a - b ∉ W := by
    by_contra! h
    apply hW
    apply top_unique
    rw [← hfull]
    apply Submodule.span_le.mpr
    rintro u ⟨a, ha, b, hb, rfl⟩
    exact h a ha b hb
  obtain ⟨a, ha, b, hb, hab⟩ := hex
  have hd : a - b ≠ 0 := by intro h; exact hab (h ▸ W.zero_mem)
  have hpair : ∀ c ∈ X, c = a ∨ c = b := by
    intro c hc
    exact eq_endpoints W a b c hab
      (hout a ha b hb hab c hc b hb) (hout a ha b hb hab a ha c hc)
  have hle : (⊤ : Submodule ℚ (Fin 3 → ℚ)) ≤ Submodule.span ℚ {a - b} := by
    rw [← hfull]
    apply Submodule.span_le.mpr
    rintro u ⟨c, hc, d, hd', rfl⟩
    rcases hpair c hc with hc' | hc' <;> rcases hpair d hd' with hd' | hd' <;> rw [hc', hd']
    · simp
    · exact Submodule.mem_span_singleton_self (a - b)
    · have heq : b - a = -(a - b) := by abel
      rw [heq]
      exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self (a - b))
    · simp
  have hdim := Submodule.finrank_mono hle
  have hdimsmall : Module.finrank ℚ (Submodule.span ℚ {a - b}) = 1 :=
    finrank_span_singleton hd
  have hdimlarge : Module.finrank ℚ (⊤ : Submodule ℚ (Fin 3 → ℚ)) = 3 := by simp
  omega

end Erdos132.RationalRankThreePencil
