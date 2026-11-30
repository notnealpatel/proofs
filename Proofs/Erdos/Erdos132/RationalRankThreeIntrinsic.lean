module

public import Erdos.Erdos132.RationalRankThreeTransport

@[expose] public section

set_option autoImplicit false

namespace Erdos132.RationalRankThree

open TwoInteriorCircle

/-- Canonical rational coordinates on the intrinsic rank-three difference space.
The choice is fixed by the standard finite-dimensional equivalence, not supplied
as an additional hypothesis. -/
noncomputable def intrinsicCoordinateEquiv (X : Finset Plane)
    (hrank : Module.finrank ℚ (differenceSpan X) = 3) :
    Q3 ≃ₗ[ℚ] differenceSpan X :=
  LinearEquiv.ofFinrankEq Q3 (differenceSpan X) (by simpa [Q3] using hrank.symm)

/-- The canonical coordinates and their inverse cancel on the difference space. -/
theorem intrinsicCoordinateEquiv_apply_symm (X : Finset Plane)
    (hrank : Module.finrank ℚ (differenceSpan X) = 3) (u : differenceSpan X) :
    intrinsicCoordinateEquiv X hrank ((intrinsicCoordinateEquiv X hrank).symm u) = u :=
  (intrinsicCoordinateEquiv X hrank).apply_symm_apply u

/-- The canonical physical map embeds rational three-space as the actual intrinsic
rational difference span. -/
noncomputable def intrinsicPhysicalMap (X : Finset Plane)
    (hrank : Module.finrank ℚ (differenceSpan X) = 3) : Q3 →ₗ[ℚ] Plane :=
  (differenceSpan X).subtype.comp (intrinsicCoordinateEquiv X hrank).toLinearMap

example (X : Finset Plane) (hrank : Module.finrank ℚ (differenceSpan X) = 3)
    (u : Q3) : intrinsicPhysicalMap X hrank u = intrinsicCoordinateEquiv X hrank u := rfl

/-- The canonical rational physical map is injective. -/
theorem intrinsicPhysicalMap_injective (X : Finset Plane)
    (hrank : Module.finrank ℚ (differenceSpan X) = 3) :
    Function.Injective (intrinsicPhysicalMap X hrank) :=
  (differenceSpan X).subtype_injective.comp (intrinsicCoordinateEquiv X hrank).injective

/-- The canonical physical range is exactly the intrinsic difference span. -/
theorem intrinsicPhysicalMap_range (X : Finset Plane)
    (hrank : Module.finrank ℚ (differenceSpan X) = 3) :
    (intrinsicPhysicalMap X hrank).range = differenceSpan X := by
  ext u
  constructor
  · rintro ⟨v, rfl⟩
    exact (intrinsicCoordinateEquiv X hrank v).property
  · intro hu
    refine ⟨(intrinsicCoordinateEquiv X hrank).symm ⟨u, hu⟩, ?_⟩
    exact congrArg Subtype.val ((intrinsicCoordinateEquiv X hrank).apply_symm_apply ⟨u, hu⟩)

/-- The intrinsic collision subspace is generated only by actually occurring,
nonzero, nonidentical, nonantipodal equal-length physical displacements. Matrices
are expressed in the fixed canonical coordinates of the intrinsic difference
space; no coordinate map, basepoint, or finite lift is an extra parameter. -/
noncomputable def intrinsicCollisionSpan (X : Finset Plane)
    (hrank : Module.finrank ℚ (differenceSpan X) = 3) :
    Submodule ℚ (Matrix (Fin 3) (Fin 3) ℚ) :=
  Submodule.span ℚ {M | ∃ u v : differenceSpan X,
    (∃ a ∈ X, ∃ b ∈ X, a ≠ b ∧ (u : Plane) = a - b) ∧
    (∃ a ∈ X, ∃ b ∈ X, a ≠ b ∧ (v : Plane) = a - b) ∧
    ‖(u : Plane)‖ = ‖(v : Plane)‖ ∧ v ≠ u ∧ v ≠ -u ∧
    M = collisionMatrix ((intrinsicCoordinateEquiv X hrank).symm u)
      ((intrinsicCoordinateEquiv X hrank).symm v)}

/-- Membership in the intrinsic collision span is exactly membership in the
rational span of the stated actual-displacement outer-product differences. -/
theorem intrinsicCollisionSpan_eq_span (X : Finset Plane)
    (hrank : Module.finrank ℚ (differenceSpan X) = 3) :
    intrinsicCollisionSpan X hrank =
      Submodule.span ℚ {M | ∃ u v : differenceSpan X,
        (∃ a ∈ X, ∃ b ∈ X, a ≠ b ∧ (u : Plane) = a - b) ∧
        (∃ a ∈ X, ∃ b ∈ X, a ≠ b ∧ (v : Plane) = a - b) ∧
        ‖(u : Plane)‖ = ‖(v : Plane)‖ ∧ v ≠ u ∧ v ≠ -u ∧
        M = collisionMatrix ((intrinsicCoordinateEquiv X hrank).symm u)
          ((intrinsicCoordinateEquiv X hrank).symm v)} := rfl

/-- Actual differences of an affine coordinate lift are exactly physical images
of its actual rational differences, with nonzero differences preserved. -/
theorem affine_lift_actual_difference_iff (X : Finset Plane) (Y : Finset Q3)
    (B : Q3 →ₗ[ℚ] Plane) (hB : Function.Injective B) (o : Plane)
    (himage : Y.image (fun u => B u + o) = X) (u : Q3) :
    (∃ a ∈ X, ∃ b ∈ X, a ≠ b ∧ B u = a - b) ↔
      (∃ a ∈ Y, ∃ b ∈ Y, a ≠ b ∧ u = a - b) := by
  constructor
  · rintro ⟨a, ha, b, hb, hab, hu⟩
    rw [← himage] at ha hb
    obtain ⟨a, haY, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b, hbY, rfl⟩ := Finset.mem_image.mp hb
    refine ⟨a, haY, b, hbY, fun heq => hab (by rw [heq]), hB ?_⟩
    rw [map_sub]
    exact hu.trans (by abel)
  · rintro ⟨a, ha, b, hb, hab, rfl⟩
    refine ⟨B a + o, ?_, B b + o, ?_, ?_, ?_⟩
    · rw [← himage]
      exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
    · rw [← himage]
      exact Finset.mem_image.mpr ⟨b, hb, rfl⟩
    · exact fun h => hab (hB (add_right_cancel h))
    · rw [map_sub]
      abel

/-- Every finite affine lift through the canonical physical map has exactly the
intrinsic actual collision span, including the nonantipodal exclusions. -/
theorem realizedCollisionSpan_eq_intrinsic (X : Finset Plane)
    (hrank : Module.finrank ℚ (differenceSpan X) = 3) (Y : Finset Q3) (o : Plane)
    (himage : Y.image (fun u => intrinsicPhysicalMap X hrank u + o) = X) :
    realizedCollisionSpan (intrinsicPhysicalMap X hrank) Y =
      intrinsicCollisionSpan X hrank := by
  let e := intrinsicCoordinateEquiv X hrank
  let B := intrinsicPhysicalMap X hrank
  have hB : Function.Injective B := intrinsicPhysicalMap_injective X hrank
  have hactual (u : Q3) := affine_lift_actual_difference_iff X Y B hB o himage u
  unfold realizedCollisionSpan intrinsicCollisionSpan
  congr 1
  ext M
  constructor
  · rintro ⟨u, v, ⟨hu, hv, hn, hne, hneg⟩, rfl⟩
    refine ⟨e u, e v, (hactual u).mpr hu, (hactual v).mpr hv, hn,
      fun h => hne (e.injective h), ?_, ?_⟩
    · intro h
      apply hneg
      apply e.injective
      exact h.trans (e.map_neg u).symm
    · change collisionMatrix u v = collisionMatrix (e.symm (e u)) (e.symm (e v))
      rw [e.symm_apply_apply, e.symm_apply_apply]
  · rintro ⟨u, v, hu, hv, hn, hne, hneg, rfl⟩
    let a := e.symm u
    let b := e.symm v
    have ha : e a = u := e.apply_symm_apply u
    have hb : e b = v := e.apply_symm_apply v
    have hBa : B a = (u : Plane) := congrArg Subtype.val ha
    have hBb : B b = (v : Plane) := congrArg Subtype.val hb
    refine ⟨a, b, ?_, rfl⟩
    refine ⟨(hactual a).mp ?_, (hactual b).mp ?_, ?_, ?_, ?_⟩
    · simpa only [hBa] using hu
    · simpa only [hBb] using hv
    · exact hBa ▸ hBb ▸ hn
    · intro h
      exact hne (hb.symm.trans ((congrArg e h).trans ha))
    · intro h
      apply hneg
      calc
        v = e b := hb.symm
        _ = e (-a) := congrArg e h
        _ = -e a := e.map_neg a
        _ = -u := congrArg Neg.neg ha

/-- A nonempty rank-three configuration has a finite affine lift through the
canonical physical map, preserving the vertex count and full difference span. -/
theorem exists_intrinsic_finite_lift (X : Finset Plane)
    (hrank : Module.finrank ℚ (differenceSpan X) = 3) (o : Plane) (ho : o ∈ X) :
    ∃ Y : Finset Q3, Y.card = X.card ∧
      Y.image (fun u => intrinsicPhysicalMap X hrank u + o) = X ∧
      Submodule.span ℚ {u | ∃ a ∈ Y, ∃ b ∈ Y, u = a - b} = ⊤ := by
  classical
  let e := intrinsicCoordinateEquiv X hrank
  let B := intrinsicPhysicalMap X hrank
  let f : {x // x ∈ X} → Q3 := fun x =>
    e.symm ⟨x.val - o, Submodule.subset_span
      ((mem_differences X (x.val - o)).mpr ⟨x.val, x.property, o, ho, rfl⟩)⟩
  have hf (x : {x // x ∈ X}) : B (f x) + o = x.val := by
    have h := congrArg Subtype.val (e.apply_symm_apply
      ⟨x.val - o, Submodule.subset_span
        ((mem_differences X (x.val - o)).mpr ⟨x.val, x.property, o, ho, rfl⟩)⟩)
    change B (f x) = x.val - o at h
    rw [h]
    abel
  let Y := X.attach.image f
  have himage : Y.image (fun u => B u + o) = X := by
    ext x
    constructor
    · intro hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
      rw [hf p]
      exact p.property
    · intro hx
      exact Finset.mem_image.mpr ⟨f ⟨x, hx⟩,
        Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩, hf ⟨x, hx⟩⟩
  have hcard : Y.card = X.card := by
    dsimp only [Y]
    rw [Finset.card_image_of_injective]
    · exact Finset.card_attach
    · intro x y heq
      apply Subtype.ext
      rw [← hf x, ← hf y, heq]
  exact ⟨Y, hcard, himage,
    RationalRankThreeCoordinates.full_span_of_affine_image X Y B
      (intrinsicPhysicalMap_injective X hrank) o himage (intrinsicPhysicalMap_range X hrank)⟩

/-- Every injective full-range rational affine parametrization gives the same
actual collision-span dimension as the canonical intrinsic definition. Thus the
dimension bound is independent of both the rational basis and the basepoint. -/
theorem finrank_realizedCollisionSpan_eq_intrinsic (X : Finset Plane)
    (hrank : Module.finrank ℚ (differenceSpan X) = 3) (Y : Finset Q3)
    (B : Q3 →ₗ[ℚ] Plane) (hB : Function.Injective B)
    (hrange : B.range = differenceSpan X) (o : Plane)
    (himage : Y.image (fun u => B u + o) = X) :
    Module.finrank ℚ (realizedCollisionSpan B Y) =
      Module.finrank ℚ (intrinsicCollisionSpan X hrank) := by
  classical
  let c := intrinsicCoordinateEquiv X hrank
  let f : Q3 ≃ₗ[ℚ] differenceSpan X :=
    (LinearEquiv.ofInjective B hB).trans (LinearEquiv.ofEq _ _ hrange)
  let e : Q3 ≃ₗ[ℚ] Q3 := f.trans c.symm
  have heq (u : Q3) : intrinsicPhysicalMap X hrank (e u) = B u := by
    change ((c (c.symm (f u)) : differenceSpan X) : Plane) = B u
    rw [c.apply_symm_apply]
    rfl
  have hmap : B.comp e.symm.toLinearMap = intrinsicPhysicalMap X hrank := by
    apply LinearMap.ext
    intro u
    change B (e.symm u) = intrinsicPhysicalMap X hrank u
    have h := heq (e.symm u)
    rw [e.apply_symm_apply] at h
    exact h.symm
  have himage' : (Y.image e).image
      (fun u => intrinsicPhysicalMap X hrank u + o) = X := by
    rw [Finset.image_image]
    have hfun : (fun u => intrinsicPhysicalMap X hrank (e u) + o) =
        (fun u => B u + o) := funext (fun u => congrArg (fun p => p + o) (heq u))
    change Y.image (fun u => intrinsicPhysicalMap X hrank (e u) + o) = X
    rw [hfun]
    exact himage
  have hdim := RationalRankThreeCoordinates.finrank_realizedCollisionSpan_image B Y e
  rw [hmap, realizedCollisionSpan_eq_intrinsic X hrank (Y.image e) o himage'] at hdim
  exact hdim.symm

/-- Taking the intrinsic difference span commutes with every rational affine
image of a finite rational configuration. -/
theorem differenceSpan_affine_image (Y : Finset Q3) (B : Q3 →ₗ[ℚ] Plane) (o : Plane) :
    differenceSpan (Y.image (fun u => B u + o)) =
      (Submodule.span ℚ {u | ∃ a ∈ Y, ∃ b ∈ Y, u = a - b}).map B := by
  classical
  unfold differenceSpan
  rw [Submodule.map_span]
  congr 1
  ext u
  constructor
  · intro hu
    obtain ⟨a, ha, b, hb, rfl⟩ := (mem_differences _ u).mp hu
    obtain ⟨a, haY, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b, hbY, rfl⟩ := Finset.mem_image.mp hb
    exact ⟨a - b, ⟨a, haY, b, hbY, rfl⟩, by rw [map_sub]; abel⟩
  · rintro ⟨v, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    apply (mem_differences _ _).mpr
    exact ⟨B a + o, Finset.mem_image.mpr ⟨a, ha, rfl⟩,
      B b + o, Finset.mem_image.mpr ⟨b, hb, rfl⟩, by rw [map_sub]; abel⟩

/-- Full injective rational three-dimensional affine coordinates give intrinsic
rational rank three, with no additional geometric premise. -/
theorem finrank_differenceSpan_affine_image (Y : Finset Q3) (B : Q3 →ₗ[ℚ] Plane)
    (hB : Function.Injective B) (o : Plane)
    (hfull : Submodule.span ℚ {u | ∃ a ∈ Y, ∃ b ∈ Y, u = a - b} = ⊤) :
    Module.finrank ℚ (differenceSpan (Y.image (fun u => B u + o))) = 3 := by
  rw [differenceSpan_affine_image, hfull, Submodule.map_top]
  rw [← (LinearEquiv.ofInjective B hB).finrank_eq]
  simp [Q3]

/-- Every actual displacement between distinct vertices has strictly positive
Euclidean length, so the intrinsic collision generators are precisely positive
length collisions rather than zero-length artifacts. -/
theorem norm_pos_of_actual_nonzero_difference (X : Finset Plane) (u : Plane)
    (hu : ∃ a ∈ X, ∃ b ∈ X, a ≠ b ∧ u = a - b) : 0 < ‖u‖ := by
  obtain ⟨a, ha, b, hb, hab, rfl⟩ := hu
  exact norm_pos_iff.mpr (sub_ne_zero.mpr hab)

end Erdos132.RationalRankThree
