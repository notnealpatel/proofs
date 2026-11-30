module

public import Erdos.Erdos132.RationalRankThreeEndpoint
public import Erdos.Erdos132.RationalRankThreeIntrinsic

public section

set_option autoImplicit false

namespace Erdos132.RationalRankThree

open TwoInteriorCircle

/-- An algebraic sufficient criterion for the two-sparse-distances conclusion
of Erdős 132: a finite planar configuration with at least five points, rational
difference rank three, and actual collision-span dimension at most two has two
distinct positive occurring distances, each realized by at most `X.card`
unordered vertex pairs. No additional coordinate, diameter, or classification
premise is required.

This is a restricted result, not a resolution of Erdős 132. The supplied
five-point fixture establishes joint nonvacuity of the hypotheses, but all its
distance multiplicities are at most two, so it does not demonstrate reach
beyond elementary sparse configurations. Applicability to dense repeated-distance
families, additional reach over existing sufficient criteria, and novelty have
not been established. -/
theorem rational_rank_three_collision_intrinsic (X : Finset Plane)
    (hcard : 5 ≤ X.card) (hrank : Module.finrank ℚ (differenceSpan X) = 3)
    (hcollision : Module.finrank ℚ (intrinsicCollisionSpan X hrank) ≤ 2) :
    TwoSparseDistances X := by
  classical
  obtain ⟨o, ho⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
  obtain ⟨Y, hYcard, himage, hfull⟩ := exists_intrinsic_finite_lift X hrank o ho
  have hdim : Module.finrank ℚ
      (realizedCollisionSpan (intrinsicPhysicalMap X hrank) Y) ≤ 2 := by
    rw [realizedCollisionSpan_eq_intrinsic X hrank Y o himage]
    exact hcollision
  have hsparse := rational_rank_three_collision (intrinsicPhysicalMap X hrank)
    (intrinsicPhysicalMap_injective X hrank) Y (by omega) hfull hdim
  have htranslate : TwoSparseDistances
      ((Y.image (intrinsicPhysicalMap X hrank)).image (fun p => p + o)) :=
    (RationalRankThreeCoordinates.twoSparseDistances_image_add_iff _ o).mpr hsparse
  rw [Finset.image_image] at htranslate
  exact himage ▸ htranslate

/-- A genuine planar five-point example jointly satisfies intrinsic rational
rank three, actual collision-span dimension at most two, and the conclusion.
This certifies consistency of the restricted theorem's complete hypotheses. -/
theorem intrinsic_collision_fixture : ∃ (X : Finset Plane)
    (hrank : Module.finrank ℚ (differenceSpan X) = 3),
    5 ≤ X.card ∧ Module.finrank ℚ (intrinsicCollisionSpan X hrank) ≤ 2 ∧
      TwoSparseDistances X := by
  classical
  obtain ⟨B, Y, hB, hcard, hfull, _hmixed, hdim, _hsparse⟩ :=
    RationalRankThreeMixedBranch.mixed_branch_fixture
  let X := Y.image B
  have himage : Y.image (fun u => B u + (0 : Plane)) = X := by
    simp only [add_zero]
    rfl
  have hrank : Module.finrank ℚ (differenceSpan X) = 3 := by
    rw [← himage]
    exact finrank_differenceSpan_affine_image Y B hB 0 hfull
  have hrange : B.range = differenceSpan X := by
    have h := differenceSpan_affine_image Y B 0
    rw [hfull, Submodule.map_top, himage] at h
    exact h.symm
  have hdim' : Module.finrank ℚ (intrinsicCollisionSpan X hrank) ≤ 2 := by
    rw [← finrank_realizedCollisionSpan_eq_intrinsic X hrank Y B hB hrange 0 himage]
    exact hdim
  have hcard' : 5 ≤ X.card := by
    dsimp only [X]
    rw [Finset.card_image_of_injective Y hB]
    exact hcard
  exact ⟨X, hrank, hcard', hdim',
    rational_rank_three_collision_intrinsic X hcard' hrank hdim'⟩

end Erdos132.RationalRankThree
