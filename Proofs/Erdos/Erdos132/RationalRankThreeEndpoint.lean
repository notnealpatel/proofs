module

public import Erdos.Erdos132.RationalRankThreeFamily
public import Erdos.Erdos132.RationalRankThreeTransport
public import Erdos.Erdos132.RationalRankThreeCommonFactor
public import Erdos.Erdos132.RationalRankThreeDiagonalCount
public import Erdos.Erdos132.RationalRankThreeMixedBranch
public import Erdos.Erdos132.PlanarDiameter

public section

set_option autoImplicit false

namespace Erdos132.RationalRankThree

open TwoInteriorCircle RationalRankThreeCoordinates

private theorem collision_zero_or_realized (B : Q3 →ₗ[ℚ] Plane)
    (hB : Function.Injective B) (X : Finset Q3)
    (a b c d : Q3) (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X)
    (hnorm : ‖B (a - b)‖ = ‖B (c - d)‖) :
    collisionMatrix (a - b) (c - d) = 0 ∨ RealizedCollision B X (a - b) (c - d) := by
  by_cases heq : c - d = a - b
  · left
    rw [heq]
    ext i j
    simp [collisionMatrix]
  by_cases hneg : c - d = -(a - b)
  · left
    rw [hneg]
    ext i j
    simp only [collisionMatrix, Pi.neg_apply, neg_mul_neg, sub_self, Matrix.zero_apply]
  right
  have hab : a ≠ b := by
    intro hab
    have hz : B (c - d) = 0 := norm_eq_zero.mp (by simpa [hab] using hnorm.symm)
    have hcd : c - d = 0 := hB (hz.trans B.map_zero.symm)
    exact heq (by rw [hab, sub_self, hcd])
  have hcd : c ≠ d := by
    intro hcd
    have hz : B (a - b) = 0 := norm_eq_zero.mp (by simpa [hcd] using hnorm)
    exact hab (sub_eq_zero.mp (hB (hz.trans B.map_zero.symm)))
  exact ⟨⟨a, ha, b, hb, hab, rfl⟩, ⟨c, hc, d, hd, hcd, rfl⟩, hnorm, heq, hneg⟩

/-- An injective rational rank-three realization with at least five vertices,
full actual difference span, and actual collision-matrix span of rank at most two
has two distinct occurring positive distances, each of multiplicity at most its
number of vertices. -/
theorem rational_rank_three_collision (B : Q3 →ₗ[ℚ] Plane)
    (hB : Function.Injective B) (X : Finset Q3) (hcard : 5 ≤ X.card)
    (hfull : Submodule.span ℚ {u | ∃ a ∈ X, ∃ b ∈ X, u = a - b} = ⊤)
    (hrank : Module.finrank ℚ (realizedCollisionSpan B X) ≤ 2) :
    TwoSparseDistances (X.image B) := by
  classical
  by_contra hnot
  obtain ⟨e, hform⟩ := RationalRankThreeFamily.realizedCollision_classification_equiv
    B hB X hfull hnot hrank
  let Y := X.image e
  let C := B.comp e.symm.toLinearMap
  have hC : Function.Injective C := hB.comp e.symm.injective
  have hYcard : 5 ≤ Y.card := by
    simpa only [Y, Finset.card_image_of_injective X e.injective] using hcard
  have hYfull : Submodule.span ℚ {u | ∃ a ∈ Y, ∃ b ∈ Y, u = a - b} = ⊤ := by
    rw [difference_span_image X e, hfull]
    rw [Submodule.map_top]
    exact LinearMap.range_eq_top.mpr e.surjective
  have hphysical : Y.image C = X.image B := physical_image_coordinate_change B X e
  have hreal (u v : Q3) (huv : RealizedCollision C Y u v) :
      RealizedCollision B X (e.symm u) (e.symm v) := by
    apply (realizedCollision_image_iff B X e (e.symm u) (e.symm v)).mp
    simpa only [e.apply_symm_apply] using huv
  have hresult : TwoSparseDistances (Y.image C) := by
    rcases hform with hcommon | hdiag | hmixed
    · apply RationalRankThreeCommonFactor.two_sparse_distances Y C hC (by omega)
      intro a ha b hb c hc d hd _hab _hcd hnorm
      rcases collision_zero_or_realized C hC Y a b c d ha hb hc hd hnorm with hz | hr
      · refine ⟨0, 0, ?_⟩
        rw [hz]
        ext i j
        fin_cases i <;> fin_cases j <;> rfl
      · simpa only [e.apply_symm_apply] using
          hcommon (e.symm (a - b)) (e.symm (c - d)) (hreal _ _ hr)
    · have hYaffine : affineSpan ℚ (Y : Set Q3) = ⊤ :=
        affineSpan_eq_top_of_difference_span Y (Finset.card_pos.mp (by omega)) hYfull
      apply RationalRankThreeDiagonal.twoSparseDistances_of_diagonal C hC Y (by omega) hYaffine
      · intro a ha b hb c hc d hd hnorm i j hij
        have hentry : collisionMatrix (a - b) (c - d) i j = 0 := by
          rcases collision_zero_or_realized C hC Y a b c d ha hb hc hd hnorm with hz | hr
          · rw [hz]; rfl
          · obtain ⟨g, hg⟩ := hdiag (e.symm (a - b)) (e.symm (c - d)) (hreal _ _ hr)
            simp only [e.apply_symm_apply] at hg
            rw [hg, Matrix.diagonal_apply_ne _ hij]
        exact sub_eq_zero.mp hentry
      · have hpos : 0 < Metric.diam (Y.image C : Set Plane) :=
          diam_pos (Y.image C) (by rw [Finset.card_image_of_injective Y hC]; omega)
        calc
          multiplicity (Y.image C) (Metric.diam (Y.image C : Set Plane)) ≤
              (Y.image C).card := multiplicity_le_card_of_dist_le (Y.image C) hpos
                (fun x hx y hy => Metric.dist_le_diam_of_mem
                  (Y.image C).finite_toSet.isBounded hx hy)
          _ = Y.card := Finset.card_image_of_injective Y hC
    · apply RationalRankThreeMixedBranch.twoSparseDistances_of_realized_mixed_collision_planes
        C hC Y hYcard hYfull
      intro u v huv
      simpa only [e.apply_symm_apply] using hmixed (e.symm u) (e.symm v) (hreal u v huv)
  exact hnot (hphysical ▸ hresult)

example : ∃ (B : Q3 →ₗ[ℚ] Plane) (X : Finset Q3), Function.Injective B ∧
    5 ≤ X.card ∧
    Submodule.span ℚ {u | ∃ a ∈ X, ∃ b ∈ X, u = a - b} = ⊤ ∧
    Module.finrank ℚ (realizedCollisionSpan B X) ≤ 2 := by
  obtain ⟨B, X, hB, hcard, hfull, _hcoll, hrank, _hresult⟩ :=
    RationalRankThreeMixedBranch.mixed_branch_fixture
  exact ⟨B, X, hB, hcard, hfull, hrank⟩

end Erdos132.RationalRankThree
