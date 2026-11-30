module

public import Erdos.Erdos132.RationalRankThreeClassification
public import Erdos.Erdos132.RationalRankThreeNegation

@[expose] public section

set_option autoImplicit false

namespace Erdos132.RationalRankThreeFamily

open TwoInteriorCircle RationalRankThree RationalRankThreeNegation
open RationalRankThreePencil

/-- The rational span of the actual displacement columns participating in
nonantipodal equal-length collisions. This is not the matrix collision span. -/
noncomputable def collisionDisplacementSpan (B : Q3 →ₗ[ℚ] Plane) (X : Finset Q3) :
    Submodule ℚ Q3 :=
  Submodule.span ℚ {q | ∃ u v, RealizedCollision B X u v ∧ (q = u ∨ q = v)}

example (B : Q3 →ₗ[ℚ] Plane) : collisionDisplacementSpan B ∅ = ⊥ := by
  simp [collisionDisplacementSpan, RealizedCollision]

/-- Both columns of every realized collision belong to its displacement span. -/
theorem columns_mem_collisionDisplacementSpan (B : Q3 →ₗ[ℚ] Plane) (X : Finset Q3)
    (u v : Q3) (h : RealizedCollision B X u v) :
    u ∈ collisionDisplacementSpan B X ∧ v ∈ collisionDisplacementSpan B X :=
  ⟨Submodule.subset_span ⟨u, v, h, Or.inl rfl⟩,
    Submodule.subset_span ⟨u, v, h, Or.inr rfl⟩⟩

/-- An actual difference outside the collision displacement span has no
nonantipodal equal-length partner among actual differences. -/
theorem collision_free_of_not_mem (B : Q3 →ₗ[ℚ] Plane) (hB : Function.Injective B)
    (X : Finset Q3) (a b : Q3) (ha : a ∈ X) (hb : b ∈ X)
    (hout : a - b ∉ collisionDisplacementSpan B X) :
    ∀ x ∈ X, ∀ y ∈ X, ‖B (x - y)‖ = ‖B (a - b)‖ →
      x - y = a - b ∨ x - y = -(a - b) := by
  have hab : a ≠ b := by
    intro h
    apply hout
    rw [h, sub_self]
    exact Submodule.zero_mem _
  have hpos : 0 < ‖B (a - b)‖ := norm_pos_of_injective B hB _ (sub_ne_zero.mpr hab)
  intro x hx y hy hnorm
  by_cases heq : x - y = a - b
  · exact Or.inl heq
  by_cases hneg : x - y = -(a - b)
  · exact Or.inr hneg
  have hxy : x ≠ y := by
    intro h
    rw [h, sub_self, map_zero, norm_zero] at hnorm
    linarith
  have hcollision : RealizedCollision B X (a - b) (x - y) :=
    ⟨⟨a, ha, b, hb, hab, rfl⟩, ⟨x, hx, y, hy, hxy, rfl⟩, hnorm.symm, heq, hneg⟩
  exact (hout (columns_mem_collisionDisplacementSpan B X _ _ hcollision).1).elim

/-- Under failure of the two-sparse-distance conclusion, any two differences
outside the collision displacement span are identical up to sign. -/
theorem outside_differences_antipodal (B : Q3 →ₗ[ℚ] Plane) (hB : Function.Injective B)
    (X : Finset Q3) (hnot : ¬TwoSparseDistances (X.image B))
    (a b : Q3) (ha : a ∈ X) (hb : b ∈ X)
    (hab : a - b ∉ collisionDisplacementSpan B X)
    (c d : Q3) (hc : c ∈ X) (hd : d ∈ X)
    (hcd : c - d ∉ collisionDisplacementSpan B X) :
    c - d = a - b ∨ c - d = -(a - b) := by
  classical
  have hane : a ≠ b := by
    intro h; apply hab; rw [h, sub_self]; exact Submodule.zero_mem _
  have hcne : c ≠ d := by
    intro h; apply hcd; rw [h, sub_self]; exact Submodule.zero_mem _
  have hfreeab := collision_free_of_not_mem B hB X a b ha hb hab
  have hfreecd := collision_free_of_not_mem B hB X c d hc hd hcd
  have hcountab := multiplicity_lt_card_of_collision_free B hB X a b ha hb hane hfreeab
  have hcountcd := multiplicity_lt_card_of_collision_free B hB X c d hc hd hcne hfreecd
  obtain ⟨hposab, hmemab⟩ := RationalRankThreeReflection.pair_occurs (X.image B) (B a) (B b)
    (Finset.mem_image.mpr ⟨a, ha, rfl⟩) (Finset.mem_image.mpr ⟨b, hb, rfl⟩)
    (fun h => hane (hB h))
  obtain ⟨hposcd, hmemcd⟩ := RationalRankThreeReflection.pair_occurs (X.image B) (B c) (B d)
    (Finset.mem_image.mpr ⟨c, hc, rfl⟩) (Finset.mem_image.mpr ⟨d, hd, rfl⟩)
    (fun h => hcne (hB h))
  simp only [dist_eq_norm, ← map_sub] at hposab hmemab hposcd hmemcd
  have hlength := sparse_lengths_eq_of_not_two (X.image B) hnot _ _
    hposab hposcd hmemab hmemcd
    (by simpa only [Finset.card_image_of_injective X hB] using hcountab.le)
    (by simpa only [Finset.card_image_of_injective X hB] using hcountcd.le)
  exact hfreeab c hc d hd hlength.symm

/-- Under the standing negation and full rational affine span, the actual
collision displacement columns span all rational three-space. -/
theorem collisionDisplacementSpan_eq_top (B : Q3 →ₗ[ℚ] Plane)
    (hB : Function.Injective B) (X : Finset Q3)
    (hfull : Submodule.span ℚ {u | ∃ a ∈ X, ∃ b ∈ X, u = a - b} = ⊤)
    (hnot : ¬TwoSparseDistances (X.image B)) : collisionDisplacementSpan B X = ⊤ := by
  apply span_eq_top_of_antipodal_outside X (collisionDisplacementSpan B X) hfull
  intro a ha b hb hab c hc d hd hcd
  exact outside_differences_antipodal B hB X hnot a b ha hb hab c d hc hd hcd


/-- Actual nonantipodal equal-length displacements are rationally independent. -/
theorem independent_of_realizedCollision (B : Q3 →ₗ[ℚ] Plane)
    (hB : Function.Injective B) (X : Finset Q3) (u v : Q3)
    (h : RealizedCollision B X u v) : LinearIndependent ℚ ![u, v] := by
  obtain ⟨a, ha, b, hb, hab, hu⟩ := h.1
  apply independent_of_equal_norm B hB u v _ h.2.2.1 h.2.2.2.1 h.2.2.2.2
  rw [hu]
  exact sub_ne_zero.mpr hab

private theorem finrank_span_pair {V : Type*} [AddCommGroup V] [Module ℚ V]
    (u v : V) (h : LinearIndependent ℚ ![u, v]) :
    Module.finrank ℚ (Submodule.span ℚ {u, v}) = 2 := by
  have hrange : Set.range ![u, v] = {u, v} := by
    ext q
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · intro hq
      rcases Set.mem_insert_iff.mp hq with hq | hq
      · exact ⟨0, hq.symm⟩
      · exact ⟨1, (Set.mem_singleton_iff.mp hq).symm⟩
  rw [← hrange]
  exact finrank_span_eq_card h

/-- If the actual collision displacements span rational three-space, two actual
collisions have independent column pairs and their displacement planes span the
whole space. No assumption on the dimension of the matrix span is needed here. -/
theorem exists_realizedCollision_planes (B : Q3 →ₗ[ℚ] Plane)
    (hB : Function.Injective B) (X : Finset Q3)
    (hW : collisionDisplacementSpan B X = ⊤) :
    ∃ u v w z : Q3, RealizedCollision B X u v ∧ RealizedCollision B X w z ∧
      LinearIndependent ℚ ![u, v] ∧ LinearIndependent ℚ ![w, z] ∧
      Submodule.span ℚ {u, v} ⊔ Submodule.span ℚ {w, z} = ⊤ := by
  classical
  have hex : ∃ u v, RealizedCollision B X u v := by
    by_contra! hnone
    have hbot : collisionDisplacementSpan B X = ⊥ := by
      simp only [collisionDisplacementSpan]
      apply le_antisymm _ bot_le
      apply Submodule.span_le.mpr
      rintro q ⟨u, v, h, hq⟩
      exact (hnone u v h).elim
    have hbad : (⊥ : Submodule ℚ Q3) = ⊤ := hbot.symm.trans hW
    exact bot_ne_top hbad
  obtain ⟨u, v, huv⟩ := hex
  have hi := independent_of_realizedCollision B hB X u v huv
  let P := Submodule.span ℚ {u, v}
  have hPdim : Module.finrank ℚ P = 2 := finrank_span_pair u v hi
  have hPne : P ≠ ⊤ := by
    intro heq
    have htopdim : Module.finrank ℚ (⊤ : Submodule ℚ Q3) = 3 := by simp [Q3]
    rw [heq] at hPdim
    omega
  have hex2 : ∃ w z, RealizedCollision B X w z ∧ (w ∉ P ∨ z ∉ P) := by
    by_contra! hnone
    apply hPne
    apply top_unique
    rw [← hW]
    apply Submodule.span_le.mpr
    rintro q ⟨w, z, hwz, hq⟩
    rcases hq with hq | hq
    · rw [hq]; exact (hnone w z hwz).1
    · rw [hq]; exact (hnone w z hwz).2
  obtain ⟨w, z, hwz, hout⟩ := hex2
  have hj := independent_of_realizedCollision B hB X w z hwz
  let Q := Submodule.span ℚ {w, z}
  have hnotle : ¬Q ≤ P := by
    intro hle
    rcases hout with hw | hz
    · exact hw (hle (Submodule.subset_span (by simp)))
    · exact hz (hle (Submodule.subset_span (by simp)))
  have hlt : P < P ⊔ Q := lt_of_le_of_ne le_sup_left (by
    intro heq
    apply hnotle
    rw [heq]
    exact le_sup_right)
  have hdim := Submodule.finrank_lt_finrank_of_lt hlt
  have hdimtop : Module.finrank ℚ (⊤ : Submodule ℚ Q3) = 3 := by simp [Q3]
  have hsum : P ⊔ Q = ⊤ := Submodule.eq_of_le_of_finrank_le le_top (by omega)
  exact ⟨u, v, w, z, huv, hwz, hi, hj, hsum⟩


private theorem collision_pair_independent (u v w z : Q3)
    (hi : LinearIndependent ℚ ![u, v]) (hj : LinearIndependent ℚ ![w, z])
    (hplanes : Submodule.span ℚ {u, v} ⊔ Submodule.span ℚ {w, z} = ⊤) :
    LinearIndependent ℚ ![collision u v, collision w z] := by
  have hne : collision u v ≠ 0 := by
    intro heq
    have hrank := collision_rank u v hi
    rw [heq] at hrank
    simp at hrank
  rw [LinearIndependent.pair_iff' hne]
  intro a ha
  have hle : Submodule.span ℚ {w, z} ≤ Submodule.span ℚ {u, v} := by
    rw [← collision_range w z hj]
    rintro q ⟨x, rfl⟩
    change (collision w z).mulVec x ∈ _
    rw [← ha, Matrix.smul_mulVec]
    apply Submodule.smul_mem
    rw [← collision_range u v hi]
    exact ⟨x, rfl⟩
  have htop : Submodule.span ℚ {u, v} = ⊤ := by
    simpa only [sup_eq_left.mpr hle] using hplanes
  have hdim := finrank_span_pair u v hi
  rw [htop] at hdim
  norm_num [Q3] at hdim

/-- Under the standing negation, full rational difference span, and matrix-span
rank at most two, two actual collisions form a basis of that matrix span, and
their displacement planes together fill rational three-space. -/
theorem exists_realizedCollision_generators (B : Q3 →ₗ[ℚ] Plane)
    (hB : Function.Injective B) (X : Finset Q3)
    (hfull : Submodule.span ℚ {u | ∃ a ∈ X, ∃ b ∈ X, u = a - b} = ⊤)
    (hnot : ¬TwoSparseDistances (X.image B))
    (hrank : Module.finrank ℚ (realizedCollisionSpan B X) ≤ 2) :
    ∃ u v w z : Q3, RealizedCollision B X u v ∧ RealizedCollision B X w z ∧
      LinearIndependent ℚ ![u, v] ∧ LinearIndependent ℚ ![w, z] ∧
      Submodule.span ℚ {u, v} ⊔ Submodule.span ℚ {w, z} = ⊤ ∧
      LinearIndependent ℚ ![collisionMatrix u v, collisionMatrix w z] ∧
      realizedCollisionSpan B X = Submodule.span ℚ {collisionMatrix u v, collisionMatrix w z} := by
  obtain ⟨u, v, w, z, huv, hwz, hi, hj, hplanes⟩ :=
    exists_realizedCollision_planes B hB X (collisionDisplacementSpan_eq_top B hB X hfull hnot)
  have hpair : LinearIndependent ℚ ![collisionMatrix u v, collisionMatrix w z] :=
    collision_pair_independent u v w z hi hj hplanes
  have hle : Submodule.span ℚ {collisionMatrix u v, collisionMatrix w z} ≤
      realizedCollisionSpan B X := by
    apply Submodule.span_le.mpr
    intro M hM
    rcases Set.mem_insert_iff.mp hM with hM | hM
    · rw [hM]; exact Submodule.subset_span ⟨u, v, huv, rfl⟩
    · rw [Set.mem_singleton_iff.mp hM]; exact Submodule.subset_span ⟨w, z, hwz, rfl⟩
  have heq := Submodule.eq_of_le_of_finrank_le hle (by
    rw [finrank_span_pair _ _ hpair]
    exact hrank)
  exact ⟨u, v, w, z, huv, hwz, hi, hj, hplanes, hpair, heq.symm⟩


/-- A single invertible rational coordinate map sends every actual collision
into one adapted pencil with two strictly negative generator minors. -/
theorem exists_realizedCollision_pencil (B : Q3 →ₗ[ℚ] Plane)
    (hB : Function.Injective B) (X : Finset Q3)
    (hfull : Submodule.span ℚ {u | ∃ a ∈ X, ∃ b ∈ X, u = a - b} = ⊤)
    (hnot : ¬TwoSparseDistances (X.image B))
    (hrank : Module.finrank ℚ (realizedCollisionSpan B X) ≤ 2) :
    ∃ (R : Matrix (Fin 3) (Fin 3) ℚ) (a b c d e f : ℚ),
      R.det ≠ 0 ∧ a*c-b^2 < 0 ∧ d*f-e^2 < 0 ∧
      ∀ u v, RealizedCollision B X u v →
        ∃ s t, R * collisionMatrix u v * R.transpose = pencil a b c d e f s t := by
  obtain ⟨u, v, w, z, huv, hwz, hi, hj, hplanes, hpair, hspan⟩ :=
    exists_realizedCollision_generators B hB X hfull hnot hrank
  obtain ⟨R, a, b, c, d, e, f, hR, hfirst, hsecond, hleft, hright⟩ :=
    exists_adapted_collision_generators u v w z hi hj hplanes
  refine ⟨R, a, b, c, d, e, f, hR, hfirst, hsecond, ?_⟩
  intro p q hpq
  have hmem : collisionMatrix p q ∈ realizedCollisionSpan B X :=
    Submodule.subset_span ⟨p, q, hpq, rfl⟩
  rw [hspan] at hmem
  obtain ⟨s, t, heq⟩ := Submodule.mem_span_pair.mp hmem
  refine ⟨s, t, ?_⟩
  rw [← heq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul]
  change s • (R * collision u v * R.transpose) +
    t • (R * collision w z * R.transpose) = _
  rw [hleft, hright]
  exact (pencil_eq_linear_combination a b c d e f s t).symm

/-- Every actual rank-at-most-two collision family of full rational affine span,
under the standing negation, has a fixed invertible rational coordinate map
putting it into common-factor form, diagonal form, or the two mixed planes. -/
theorem realizedCollision_classification (B : Q3 →ₗ[ℚ] Plane)
    (hB : Function.Injective B) (X : Finset Q3)
    (hfull : Submodule.span ℚ {u | ∃ a ∈ X, ∃ b ∈ X, u = a - b} = ⊤)
    (hnot : ¬TwoSparseDistances (X.image B))
    (hrank : Module.finrank ℚ (realizedCollisionSpan B X) ≤ 2) :
    ∃ R : Matrix (Fin 3) (Fin 3) ℚ, R.det ≠ 0 ∧
      ((∀ u v, RealizedCollision B X u v → ∃ s t : ℚ,
          R * collisionMatrix u v * R.transpose = !![0, s, t; s, 0, 0; t, 0, 0]) ∨
       (∀ u v, RealizedCollision B X u v → ∃ g : Fin 3 → ℚ,
          R * collisionMatrix u v * R.transpose = Matrix.diagonal g) ∨
       (∀ u v, RealizedCollision B X u v →
          (R.mulVec u 2 = 0 ∧ R.mulVec v 2 = 0) ∨
          (R.mulVec u 1 = 0 ∧ R.mulVec v 1 = 0))) := by
  obtain ⟨R, a, b, c, d, e, f, hR, hfirst, hsecond, hpencil⟩ :=
    exists_realizedCollision_pencil B hB X hfull hnot hrank
  rcases adapted_pencil_classification a b c d e f hfirst hsecond with hcommon | hdiag | hmixed
  · obtain ⟨T, hT, hform⟩ := hcommon
    refine ⟨T * R, ?_, Or.inl ?_⟩
    · rw [Matrix.det_mul]; exact mul_ne_zero hT hR
    · intro u v huv
      obtain ⟨s, t, hst⟩ := hpencil u v huv
      refine ⟨s, t, ?_⟩
      calc
        (T * R) * collisionMatrix u v * (T * R).transpose =
            T * (R * collisionMatrix u v * R.transpose) * T.transpose := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = T * pencil a b c d e f s t * T.transpose := by rw [hst]
        _ = _ := hform s t
  · obtain ⟨T, hT, hform⟩ := hdiag
    refine ⟨T * R, ?_, Or.inr (Or.inl ?_)⟩
    · rw [Matrix.det_mul]; exact mul_ne_zero hT hR
    · intro u v huv
      obtain ⟨s, t, hst⟩ := hpencil u v huv
      obtain ⟨g, hg⟩ := hform s t
      refine ⟨g, ?_⟩
      calc
        (T * R) * collisionMatrix u v * (T * R).transpose =
            T * (R * collisionMatrix u v * R.transpose) * T.transpose := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = T * pencil a b c d e f s t * T.transpose := by rw [hst]
        _ = _ := hg
  · refine ⟨R, hR, Or.inr (Or.inr ?_)⟩
    intro u v huv
    apply hmixed (R.mulVec u) (R.mulVec v)
      (independent_mulVec R hR u v (independent_of_realizedCollision B hB X u v huv))
    obtain ⟨s, t, hst⟩ := hpencil u v huv
    exact ⟨s, t, (collision_congruence R u v).trans hst⟩


/-- The actual-family classifier as a rational linear equivalence acting on
displacement columns. The common-factor and diagonal alternatives concern all
actual collisions, and the mixed alternative concerns both actual columns. -/
theorem realizedCollision_classification_equiv (B : Q3 →ₗ[ℚ] Plane)
    (hB : Function.Injective B) (X : Finset Q3)
    (hfull : Submodule.span ℚ {u | ∃ a ∈ X, ∃ b ∈ X, u = a - b} = ⊤)
    (hnot : ¬TwoSparseDistances (X.image B))
    (hrank : Module.finrank ℚ (realizedCollisionSpan B X) ≤ 2) :
    ∃ e : Q3 ≃ₗ[ℚ] Q3,
      ((∀ u v, RealizedCollision B X u v → ∃ s t : ℚ,
          collisionMatrix (e u) (e v) = !![0, s, t; s, 0, 0; t, 0, 0]) ∨
       (∀ u v, RealizedCollision B X u v → ∃ g : Fin 3 → ℚ,
          collisionMatrix (e u) (e v) = Matrix.diagonal g) ∨
       (∀ u v, RealizedCollision B X u v →
          (e u 2 = 0 ∧ e v 2 = 0) ∨ (e u 1 = 0 ∧ e v 1 = 0))) := by
  obtain ⟨R, hR, hform⟩ := realizedCollision_classification B hB X hfull hnot hrank
  let e : Q3 ≃ₗ[ℚ] Q3 := R.toLinearEquiv' (Matrix.invertibleOfIsUnitDet R
    (isUnit_iff_ne_zero.mpr hR))
  have hcong (u v : Q3) : collisionMatrix (e u) (e v) =
      R * collisionMatrix u v * R.transpose := collision_congruence R u v
  refine ⟨e, ?_⟩
  rcases hform with hc | hd | hm
  · left
    intro u v huv
    rw [hcong]
    exact hc u v huv
  · right; left
    intro u v huv
    rw [hcong]
    exact hd u v huv
  · right; right
    exact hm

end Erdos132.RationalRankThreeFamily
