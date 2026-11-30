module

public import Erdos.Erdos132.RationalRankThreeCoordinates
public import Erdos.Erdos132.RationalRankThreeReflection
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section

set_option autoImplicit false

namespace Erdos132.RationalRankThreeCommonFactor

open TwoInteriorCircle RationalRankThree

/-- For nonzero `a`, an oriented orthonormal frame whose first axis points along
`a`. At zero, the totalized definition returns zero and is not an isometry. -/
noncomputable def frame (a p : Plane) : Plane :=
  WithLp.toLp 2 ![(a 0 * p 0 + a 1 * p 1) / ‖a‖,
    (a 0 * p 1 - a 1 * p 0) / ‖a‖]

example (p : Plane) : frame (WithLp.toLp 2 ![1,0]) p = p := by
  ext i
  fin_cases i <;> simp [frame, EuclideanSpace.norm_eq, Fin.sum_univ_two]

private theorem plane_norm_sq (p : Plane) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-- The normalized directional coordinates preserve all Euclidean distances when
`a` is nonzero. No positive-definite three-dimensional Gram form is assumed. -/
theorem frame_isometry (a : Plane) (ha : a ≠ 0) : Isometry (frame a) := by
  have hn : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  apply Isometry.of_dist_eq
  intro p q
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp only [dist_eq_norm]
  rw [plane_norm_sq, plane_norm_sq]
  change ((a 0 * p 0 + a 1 * p 1) / ‖a‖ -
      (a 0 * q 0 + a 1 * q 1) / ‖a‖) ^ 2 +
    ((a 0 * p 1 - a 1 * p 0) / ‖a‖ -
      (a 0 * q 1 - a 1 * q 0) / ‖a‖) ^ 2 =
    (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2
  field_simp
  nlinarith [plane_norm_sq a]

/-- A rational linear realization is determined by its three coordinate vectors. -/
theorem realization_coordinates (B : Q3 →ₗ[ℚ] Plane) (u : Q3) :
    B u = u 0 • B (Pi.single 0 1) + u 1 • B (Pi.single 1 1) +
      u 2 • B (Pi.single 2 1) := by
  have hu : u = u 0 • Pi.single 0 1 + u 1 • Pi.single 1 1 + u 2 • Pi.single 2 1 := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [hu]
  simp only [map_add, map_smul]

/-- Standard common-factor containment forces equality of all coordinate squares
and of the product of coordinates one and two. -/
theorem collision_invariants (u v : Q3) (s t : ℚ)
    (h : collisionMatrix u v = !![0,s,t; s,0,0; t,0,0]) :
    (∀ i, u i ^ 2 = v i ^ 2) ∧ u 1 * u 2 = v 1 * v 2 := by
  constructor
  · intro i
    have hi := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ => M i i) h
    fin_cases i <;> norm_num [collisionMatrix] at hi ⊢ <;> nlinarith
  · have hi := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ => M 1 2) h
    change u 1 * u 2 - v 1 * v 2 = 0 at hi
    linarith

/-- Common-factor collisions have equal absolute components in the single physical
frame directed by `B e₀`, provided their physical lengths agree. -/
theorem collision_frame_components (B : Q3 →ₗ[ℚ] Plane)
    (_ha : B (Pi.single 0 1) ≠ 0) (u v : Q3)
    (hlen : ‖B u‖ = ‖B v‖) (s t : ℚ)
    (h : collisionMatrix u v = !![0,s,t; s,0,0; t,0,0]) :
    ∀ i : Fin 2, |frame (B (Pi.single 0 1)) (B u) i| =
      |frame (B (Pi.single 0 1)) (B v) i| := by
  obtain ⟨hsq, hprod⟩ := collision_invariants u v s t h
  have hs1 : (u 1 : ℝ) ^ 2 = (v 1 : ℝ) ^ 2 := by exact_mod_cast hsq 1
  have hs2 : (u 2 : ℝ) ^ 2 = (v 2 : ℝ) ^ 2 := by exact_mod_cast hsq 2
  have hp : (u 1 : ℝ) * (u 2 : ℝ) = (v 1 : ℝ) * (v 2 : ℝ) := by
    exact_mod_cast hprod
  let a := B (Pi.single 0 1)
  let b := B (Pi.single 1 1)
  let c := B (Pi.single 2 1)
  have hcoord (w : Q3) (i : Fin 2) :
      B w i = (w 0 : ℝ) * a i + (w 1 : ℝ) * b i + (w 2 : ℝ) * c i := by
    rw [realization_coordinates B w]
    simp [a, b, c, PiLp.add_apply, PiLp.smul_apply, Rat.smul_def]
  have hdet : (a 0 * B u 1 - a 1 * B u 0) ^ 2 =
      (a 0 * B v 1 - a 1 * B v 0) ^ 2 := by
    simp only [hcoord]
    linear_combination
      (a 0 * b 1 - a 1 * b 0) ^ 2 * hs1 +
      (a 0 * c 1 - a 1 * c 0) ^ 2 * hs2 +
      (2 * (a 0 * b 1 - a 1 * b 0) * (a 0 * c 1 - a 1 * c 0)) * hp
  have hnorm : (B u 0) ^ 2 + (B u 1) ^ 2 = (B v 0) ^ 2 + (B v 1) ^ 2 := by
    calc
      _ = ‖B u‖ ^ 2 := (plane_norm_sq (B u)).symm
      _ = ‖B v‖ ^ 2 := congrArg (fun x : ℝ => x ^ 2) hlen
      _ = _ := plane_norm_sq (B v)
  have hdot : (a 0 * B u 0 + a 1 * B u 1) ^ 2 =
      (a 0 * B v 0 + a 1 * B v 1) ^ 2 := by
    linear_combination (a 0 ^ 2 + a 1 ^ 2) * hnorm - hdet
  intro i
  apply (sq_eq_sq_iff_abs_eq_abs _ _).mp
  fin_cases i
  · simpa [frame, a, div_pow] using congrArg (fun x : ℝ => x / ‖a‖ ^ 2) hdot
  · simpa [frame, a, div_pow] using congrArg (fun x : ℝ => x / ‖a‖ ^ 2) hdet

/-- Directional coordinates commute with taking physical displacements. -/
theorem frame_sub (a p q : Plane) : frame a (p - q) = frame a p - frame a q := by
  ext i
  fin_cases i <;>
    simp only [frame, Fin.isValue, PiLp.sub_apply, sub_div, Fin.zero_eta,
      Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> ring

/-- Common-factor containment for all genuine equal-length pairs gives a single
isometric physical frame satisfying the exact fixed-frame reflection hypothesis. -/
theorem fixed_frame (X : Finset Q3) (B : Q3 →ₗ[ℚ] Plane)
    (hB : Function.Injective B)
    (hcollision : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, ∀ w ∈ X,
      x ≠ y → z ≠ w → ‖B (x-y)‖ = ‖B (z-w)‖ →
      ∃ s t : ℚ, collisionMatrix (x-y) (z-w) = !![0,s,t; s,0,0; t,0,0]) :
    ∃ F : Plane → Plane, Isometry F ∧
      ∀ p ∈ (X.image B).image F, ∀ q ∈ (X.image B).image F,
      ∀ r ∈ (X.image B).image F, ∀ s ∈ (X.image B).image F,
      dist p q = dist r s → ∀ i : Fin 2, |p i - q i| = |r i - s i| := by
  classical
  have he : (Pi.single 0 1 : Q3) ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    norm_num at h0
  have ha : B (Pi.single 0 1) ≠ 0 := by
    intro h
    exact he (hB (h.trans B.map_zero.symm))
  let F := frame (B (Pi.single 0 1))
  have hF : Isometry F := frame_isometry _ ha
  refine ⟨F, hF, ?_⟩
  intro p hp q hq r hr s hs hlen i
  obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp'
  obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hq'
  obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hr'
  obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hs'
  by_cases hxy : x = y
  · subst y
    have hzw : F (B z) = F (B w) := dist_eq_zero.mp (by simpa using hlen.symm)
    rw [hzw]
    simp
  by_cases hzw : z = w
  · subst w
    have hxy' : F (B x) = F (B y) := dist_eq_zero.mp (by simpa using hlen)
    rw [hxy']
    simp
  have hn : ‖B (x-y)‖ = ‖B (z-w)‖ := by
    simpa only [hF.dist_eq, dist_eq_norm, map_sub] using hlen
  obtain ⟨s, t, hst⟩ := hcollision x hx y hy z hz w hw hxy hzw hn
  have hc := collision_frame_components B ha (x-y) (z-w) hn s t hst i
  simpa only [map_sub, frame_sub, PiLp.sub_apply] using hc

/-- If every equal-length collision matrix belongs to the standard common-factor
plane, four injectively realized rational-coordinate points already have two
positive distinct sparse distances, counted by genuine unordered pairs. -/
theorem two_sparse_distances (X : Finset Q3) (B : Q3 →ₗ[ℚ] Plane)
    (hB : Function.Injective B) (hcard : 4 ≤ X.card)
    (hcollision : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, ∀ w ∈ X,
      x ≠ y → z ≠ w → ‖B (x-y)‖ = ‖B (z-w)‖ →
      ∃ s t : ℚ, collisionMatrix (x-y) (z-w) = !![0,s,t; s,0,0; t,0,0]) :
    TwoSparseDistances (X.image B) := by
  classical
  obtain ⟨F, hF, hreflection⟩ := fixed_frame X B hB hcollision
  have hcB : (X.image B).card = X.card := Finset.card_image_of_injective X hB
  have hcF : ((X.image B).image F).card = (X.image B).card :=
    Finset.card_image_of_injective _ hF.injective
  have hc : 4 ≤ ((X.image B).image F).card := by omega
  have ht := RationalRankThreeReflection.two_sparse_distances _ hc hreflection
  have hm (d : ℝ) : multiplicity ((X.image B).image F) d = multiplicity (X.image B) d :=
    RationalRankThreeCoordinates.multiplicity_image_of_dist_preserving
      (X.image B) F hF.injective hF.dist_eq d
  simpa only [TwoSparseDistances, hm, hcF] using ht

/-- Translating an injectively realized common-factor configuration preserves the
same two genuine sparse distances and all their unordered multiplicities. -/
theorem two_sparse_distances_affine (X : Finset Q3) (B : Q3 →ₗ[ℚ] Plane)
    (hB : Function.Injective B) (hcard : 4 ≤ X.card)
    (hcollision : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, ∀ w ∈ X,
      x ≠ y → z ≠ w → ‖B (x-y)‖ = ‖B (z-w)‖ →
      ∃ s t : ℚ, collisionMatrix (x-y) (z-w) = !![0,s,t; s,0,0; t,0,0])
    (o : Plane) : TwoSparseDistances (X.image (fun u => B u + o)) := by
  classical
  have ht := (RationalRankThreeCoordinates.twoSparseDistances_image_add_iff
    (X.image B) o).mpr (two_sparse_distances X B hB hcard hcollision)
  simpa only [Finset.image_image, Function.comp_def] using ht

/-- Joint non-vacuity: An injective rational three-coordinate realization and four
actual distinct points satisfy all hypotheses of the common-factor theorem. The
fixture is collinear, but its realization is injective on the entire `Q3`. -/
theorem common_factor_fixture : ∃ (X : Finset Q3) (B : Q3 →ₗ[ℚ] Plane),
    Function.Injective B ∧ 4 ≤ X.card ∧
    (∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, ∀ w ∈ X,
      x ≠ y → z ≠ w → ‖B (x-y)‖ = ‖B (z-w)‖ →
      ∃ s t : ℚ, collisionMatrix (x-y) (z-w) = !![0,s,t; s,0,0; t,0,0]) := by
  classical
  let B : Q3 →ₗ[ℚ] Plane :=
    { toFun := fun u => WithLp.toLp 2 ![(u 0 : ℝ) + Real.sqrt 2 * (u 1 : ℝ), (u 2 : ℝ)]
      map_add' := by
        intro u v
        ext i
        fin_cases i <;>
          (simp only [Fin.isValue, Pi.add_apply, Rat.cast_add, mul_add, Fin.zero_eta,
            Matrix.cons_val_zero, PiLp.add_apply, Fin.mk_one, Matrix.cons_val_one,
            Matrix.cons_val_fin_one] <;> ring)
      map_smul' := by
        intro r u
        ext i
        fin_cases i <;>
          (simp only [Fin.isValue, Pi.smul_apply, smul_eq_mul, Rat.cast_mul, Fin.zero_eta,
            Matrix.cons_val_zero, eq_ratCast, Rat.cast_eq_id, id_eq, PiLp.smul_apply,
            smul_add, Rat.smul_def, add_right_inj, Fin.mk_one, Matrix.cons_val_one,
            Matrix.cons_val_fin_one] <;> ring) }
  have hB0 : B (Pi.single 0 1) = WithLp.toLp 2 ![1,0] := by simp [B]
  have hB1 : B (Pi.single 1 1) = WithLp.toLp 2 ![Real.sqrt 2,0] := by simp [B]
  have hB2 : B (Pi.single 2 1) = WithLp.toLp 2 ![0,1] := by simp [B]
  have hker (u : Q3) (hu : B u = 0) : u = 0 := by
    have hx : (u 0 : ℝ) + Real.sqrt 2 * (u 1 : ℝ) = 0 := by
      exact congrArg (fun p : Plane => p 0) hu
    have hy : u 2 = 0 := by
      have hy' : (u 2 : ℝ) = 0 := congrArg (fun p : Plane => p 1) hu
      exact_mod_cast hy'
    have h1 : u 1 = 0 := by
      by_contra hn
      have hir : Irrational (Real.sqrt 2 * (u 1 : ℝ)) := irrational_sqrt_two.mul_ratCast hn
      apply hir.ne_rat (-u 0)
      push_cast
      linarith
    have h0 : u 0 = 0 := by
      rw [h1] at hx
      norm_num at hx
      exact_mod_cast hx
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact hy
  have hB : Function.Injective B := by
    intro u v huv
    apply sub_eq_zero.mp
    apply hker
    rw [map_sub, huv, sub_self]
  let e : Q3 := Pi.single 0 1
  let X : Finset Q3 := {0, e, 2 • e, 3 • e}
  have hcard : 4 ≤ X.card := by
    norm_num [X, e, Finset.card_insert_of_notMem, funext_iff, Fin.forall_fin_succ, Pi.single_apply]
  have hcoords : ∀ x ∈ X, x 1 = 0 ∧ x 2 = 0 := by
    intro x hx
    simp only [X, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [e]
  refine ⟨X, B, hB, hcard, ?_⟩
  intro x hx y hy z hz w hw _hxy _hzw hlen
  have hx' := hcoords x hx
  have hy' := hcoords y hy
  have hz' := hcoords z hz
  have hw' := hcoords w hw
  have hnorm : ‖B (x-y)‖ ^ 2 = ‖B (z-w)‖ ^ 2 := congrArg (fun r : ℝ => r ^ 2) hlen
  rw [plane_norm_sq, plane_norm_sq] at hnorm
  have h00 : (x 0 - y 0) ^ 2 = (z 0 - w 0) ^ 2 := by
    have hc : ((x 0 : ℝ) - (y 0 : ℝ)) ^ 2 = ((z 0 : ℝ) - (w 0 : ℝ)) ^ 2 := by
      simpa [B, hx'.1, hx'.2, hy'.1, hy'.2, hz'.1, hz'.2, hw'.1, hw'.2] using hnorm
    exact_mod_cast hc
  refine ⟨0, 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [collisionMatrix, Fin.zero_eta, Fin.isValue, Pi.sub_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Fin.mk_one,
      hx'.1, hy'.1, sub_self, mul_zero, hz'.1, hw'.1, Matrix.cons_val_one,
      Fin.reduceFinMk, hx'.2, hy'.2, hz'.2, hw'.2, Matrix.cons_val, zero_mul] <;>
      nlinarith [h00])

end Erdos132.RationalRankThreeCommonFactor
