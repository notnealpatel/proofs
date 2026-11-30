module

public import Erdos.Erdos132.RationalRankThreeCoordinates
public import Erdos.Erdos132.RationalRankThreePencil

@[expose] public section

set_option autoImplicit false

namespace Erdos132.RationalRankThreeCoordinates

open RationalRankThree

/-- Changing rational displacement coordinates acts on collision matrices by
congruence, giving a linear equivalence on their ambient matrix space. -/
noncomputable def collisionCongruence (e : Q3 ≃ₗ[ℚ] Q3) :
    Matrix (Fin 3) (Fin 3) ℚ ≃ₗ[ℚ] Matrix (Fin 3) (Fin 3) ℚ := by
  let R := LinearMap.toMatrix' e.toLinearMap
  let S := LinearMap.toMatrix' e.symm.toLinearMap
  have hSR : S * R = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have hid : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by
      apply LinearMap.ext
      intro u
      exact e.symm_apply_apply u
    rw [hid, LinearMap.toMatrix'_id]
  have hRS : R * S = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have hid : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
      apply LinearMap.ext
      intro u
      exact e.apply_symm_apply u
    rw [hid, LinearMap.toMatrix'_id]
  let L : Matrix (Fin 3) (Fin 3) ℚ →ₗ[ℚ] Matrix (Fin 3) (Fin 3) ℚ :=
    { toFun := fun M => R * M * R.transpose
      map_add' := by intro M N; simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := by intro c M; simp [Matrix.mul_smul, Matrix.smul_mul] }
  refine { L with
    invFun := fun M => S * M * S.transpose
    left_inv := ?_
    right_inv := ?_ }
  · intro M
    change S * (R * M * R.transpose) * S.transpose = M
    calc
      _ = (S * R) * M * (S * R).transpose := by
        rw [Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
      _ = M := by rw [hSR]; simp
  · intro M
    change R * (S * M * S.transpose) * R.transpose = M
    calc
      _ = (R * S) * M * (R * S).transpose := by
        rw [Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
      _ = M := by rw [hRS]; simp

example (M : Matrix (Fin 3) (Fin 3) ℚ) :
    collisionCongruence (LinearEquiv.refl ℚ Q3) M = M := by
  change LinearMap.toMatrix' (LinearMap.id : Q3 →ₗ[ℚ] Q3) * M *
    (LinearMap.toMatrix' (LinearMap.id : Q3 →ₗ[ℚ] Q3)).transpose = M
  rw [LinearMap.toMatrix'_id]
  simp

/-- The collision of transformed displacements is the congruence transform of
its original collision matrix. -/
theorem collisionCongruence_apply_collision (e : Q3 ≃ₗ[ℚ] Q3) (u v : Q3) :
    collisionCongruence e (collisionMatrix u v) = collisionMatrix (e u) (e v) := by
  change LinearMap.toMatrix' e.toLinearMap * collisionMatrix u v *
    (LinearMap.toMatrix' e.toLinearMap).transpose = collisionMatrix (e u) (e v)
  have hu : (LinearMap.toMatrix' e.toLinearMap).mulVec u = e u := by
    exact LinearMap.congr_fun (LinearMap.toMatrix'.symm_apply_apply e.toLinearMap) u
  have hv : (LinearMap.toMatrix' e.toLinearMap).mulVec v = e v := by
    exact LinearMap.congr_fun (LinearMap.toMatrix'.symm_apply_apply e.toLinearMap) v
  rw [← hu, ← hv]
  exact (RationalRankThreePencil.collision_congruence
    (LinearMap.toMatrix' e.toLinearMap) u v).symm

/-- Realized, nonantipodal collisions are unchanged by an invertible rational
coordinate change with the inverse change in the physical map. -/
theorem realizedCollision_image_iff (B : Q3 →ₗ[ℚ] TwoInteriorCircle.Plane)
    (X : Finset Q3) (e : Q3 ≃ₗ[ℚ] Q3) (u v : Q3) :
    RealizedCollision (B.comp e.symm.toLinearMap) (X.image e) (e u) (e v) ↔
      RealizedCollision B X u v := by
  classical
  have hw (w : Q3) :
      (∃ a ∈ X.image e, ∃ b ∈ X.image e, a ≠ b ∧ e w = a - b) ↔
      (∃ a ∈ X, ∃ b ∈ X, a ≠ b ∧ w = a - b) := by
    constructor
    · rintro ⟨a, ha, b, hb, hab, hw⟩
      obtain ⟨a, haX, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b, hbX, rfl⟩ := Finset.mem_image.mp hb
      refine ⟨a, haX, b, hbX, fun heq => hab (congrArg e heq), ?_⟩
      exact e.injective (hw.trans (e.map_sub a b).symm)
    · rintro ⟨a, ha, b, hb, hab, rfl⟩
      exact ⟨e a, Finset.mem_image.mpr ⟨a, ha, rfl⟩,
        e b, Finset.mem_image.mpr ⟨b, hb, rfl⟩,
        fun heq => hab (e.injective heq), e.map_sub a b⟩
  simp only [RealizedCollision, LinearMap.comp_apply, LinearEquiv.coe_coe,
    e.symm_apply_apply]
  rw [hw, hw]
  constructor
  · rintro ⟨hu, hv, hn, hne, hneg⟩
    exact ⟨hu, hv, hn, fun h => hne (congrArg e h),
      fun h => hneg (by rw [h, map_neg])⟩
  · rintro ⟨hu, hv, hn, hne, hneg⟩
    exact ⟨hu, hv, hn, fun h => hne (e.injective h),
      fun h => hneg (e.injective (h.trans (e.map_neg u).symm))⟩

/-- The entire span of actual collision matrices transforms by the same fixed
congruence equivalence; no unobserved collision matrices are added. -/
theorem realizedCollisionSpan_image (B : Q3 →ₗ[ℚ] TwoInteriorCircle.Plane)
    (X : Finset Q3) (e : Q3 ≃ₗ[ℚ] Q3) :
    realizedCollisionSpan (B.comp e.symm.toLinearMap) (X.image e) =
      (realizedCollisionSpan B X).map (collisionCongruence e).toLinearMap := by
  classical
  unfold realizedCollisionSpan
  rw [Submodule.map_span]
  congr 1
  ext M
  constructor
  · rintro ⟨u, v, huv, rfl⟩
    let a := e.symm u
    let b := e.symm v
    have heqa : e a = u := e.apply_symm_apply u
    have heqb : e b = v := e.apply_symm_apply v
    have hab : RealizedCollision B X a b := by
      apply (realizedCollision_image_iff B X e a b).mp
      simpa only [heqa, heqb] using huv
    refine ⟨collisionMatrix a b, ⟨a, b, hab, rfl⟩, ?_⟩
    simpa only [LinearEquiv.coe_toLinearMap, collisionCongruence_apply_collision,
      heqa, heqb]
  · rintro ⟨N, ⟨u, v, huv, rfl⟩, rfl⟩
    refine ⟨e u, e v, (realizedCollision_image_iff B X e u v).mpr huv, ?_⟩
    exact collisionCongruence_apply_collision e u v

/-- Invertible rational coordinate changes preserve the dimension of the span
of actually realized nonantipodal equal-length collision matrices. -/
theorem finrank_realizedCollisionSpan_image
    (B : Q3 →ₗ[ℚ] TwoInteriorCircle.Plane) (X : Finset Q3) (e : Q3 ≃ₗ[ℚ] Q3) :
    Module.finrank ℚ (realizedCollisionSpan (B.comp e.symm.toLinearMap) (X.image e)) =
      Module.finrank ℚ (realizedCollisionSpan B X) := by
  rw [realizedCollisionSpan_image]
  exact (collisionCongruence e).finrank_map_eq (realizedCollisionSpan B X)

/-- Full rational span of the actual differences of a nonempty finite set
implies full affine span of its vertices. -/
theorem affineSpan_eq_top_of_difference_span (X : Finset Q3) (hX : X.Nonempty)
    (hspan : Submodule.span ℚ {u | ∃ a ∈ X, ∃ b ∈ X, u = a - b} = ⊤) :
    affineSpan ℚ (X : Set Q3) = ⊤ := by
  apply (AffineSubspace.direction_eq_top_iff_of_nonempty
    (show (affineSpan ℚ (X : Set Q3) : Set Q3).Nonempty from
      hX.to_set.mono (subset_affineSpan ℚ (X : Set Q3)))).mp
  rw [direction_affineSpan]
  apply top_unique
  rw [← hspan]
  apply Submodule.span_le.mpr
  rintro u ⟨a, ha, b, hb, rfl⟩
  exact vsub_mem_vectorSpan ℚ ha hb

/-- The span of actual differences transforms functorially under an invertible
rational change of vertex coordinates. -/
theorem difference_span_image (X : Finset Q3) (e : Q3 ≃ₗ[ℚ] Q3) :
    Submodule.span ℚ {u | ∃ a ∈ X.image e, ∃ b ∈ X.image e, u = a - b} =
      (Submodule.span ℚ {u | ∃ a ∈ X, ∃ b ∈ X, u = a - b}).map e.toLinearMap := by
  classical
  rw [Submodule.map_span]
  congr 1
  ext u
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    obtain ⟨a, haX, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b, hbX, rfl⟩ := Finset.mem_image.mp hb
    exact ⟨a - b, ⟨a, haX, b, hbX, rfl⟩, e.map_sub a b⟩
  · rintro ⟨v, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨e a, Finset.mem_image.mpr ⟨a, ha, rfl⟩,
      e b, Finset.mem_image.mpr ⟨b, hb, rfl⟩, e.map_sub a b⟩

/-- An inverse change of the physical linear map cancels an invertible change
of rational vertices, exactly preserving the finite planar configuration. -/
theorem physical_image_coordinate_change (B : Q3 →ₗ[ℚ] TwoInteriorCircle.Plane)
    (X : Finset Q3) (e : Q3 ≃ₗ[ℚ] Q3) :
    (X.image e).image (B.comp e.symm.toLinearMap) = X.image B := by
  classical
  rw [Finset.image_image]
  congr 1
  funext u
  exact congrArg B (e.symm_apply_apply u)

end Erdos132.RationalRankThreeCoordinates
