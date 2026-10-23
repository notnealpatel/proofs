import Erdos.Erdos132.RationalRankThreeEndpoint

set_option autoImplicit false

namespace Erdos132.RationalRankThree

/-- The original quarantined coordinate contract, now discharged by the
production restricted rational-rank-three theorem. The collision subspace is
generated only by actually realized, nonantipodal, equal-length displacement
collisions. The physical map is rational-linear and injective; no real
positive-definite three-dimensional Gram form is assumed. -/
theorem rational_rank_three_collision_candidate
    (B : Q3 →ₗ[ℚ] TwoInteriorCircle.Plane) (hB : Function.Injective B)
    (X : Finset Q3) (hcard : 5 ≤ X.card)
    (hfull : Submodule.span ℚ {u : Q3 | ∃ a ∈ X, ∃ b ∈ X, u = a - b} = ⊤)
    (hcollision : Module.finrank ℚ (realizedCollisionSpan B X) ≤ 2) :
    TwoSparseDistances (X.image B) := by
  exact rational_rank_three_collision B hB X hcard hfull hcollision

end Erdos132.RationalRankThree
