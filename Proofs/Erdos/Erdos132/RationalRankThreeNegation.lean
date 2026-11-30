module

public import Erdos.Erdos132.RationalRankThree
public import Erdos.Erdos132.RationalRankThreeReflection

@[expose] public section

set_option autoImplicit false

namespace Erdos132.RationalRankThreeNegation

open TwoInteriorCircle RationalRankThree

/-- A single nonzero antipodal displacement class has strictly fewer unordered
edges than vertices in every nonempty finite planar set. The missing outgoing
edge at a maximizer rules out translation cycles. -/
theorem multiplicity_lt_card_of_fixed_displacement (X : Finset Plane)
    (hX : X.Nonempty) (a : Plane) (ha : a ≠ 0) (d : ℝ)
    (hclass : ∀ x ∈ X, ∀ y ∈ X, dist x y = d → x - y = a ∨ x - y = -a) :
    multiplicity X d < X.card := by
  classical
  have hcoord : ∃ i : Fin 2, a i ≠ 0 := by
    by_contra! hz
    apply ha
    ext i
    exact hz i
  obtain ⟨i, hi⟩ := hcoord
  obtain ⟨p, hp, hmax⟩ := X.exists_max_image (fun x : Plane => a i * x i) hX
  let S := X.filter fun x => x + a ∈ X
  have hpnot : p ∉ S := by
    intro hmem
    have hpa := (Finset.mem_filter.mp hmem).2
    have hbound := hmax (p + a) hpa
    have hsq : 0 < a i * a i := mul_self_pos.mpr hi
    simp only [PiLp.add_apply] at hbound
    nlinarith
  have hScard : S.card < X.card := by
    apply Finset.card_lt_card
    exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, by
      intro heq
      exact hpnot (heq.symm ▸ hp)⟩
  have hsub : (pairs X).filter (fun e => pairDist e = d) ⊆
      S.image (fun x => s(x, x + a)) := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨hepair, hed⟩ := Finset.mem_filter.mp he
      obtain ⟨hx, hy, hxy⟩ := (mk_mem_pairs X x y).mp hepair
      rcases hclass x hx y hy hed with hpos | hneg
      · have hxa : y + a = x := by rw [← hpos]; abel
        exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hxa.symm ▸ hx⟩,
          by rw [hxa]; exact Sym2.eq_swap⟩
      · have hya : x + a = y := by
          apply sub_eq_zero.mp
          calc
            x + a - y = (x - y) + a := by abel
            _ = 0 := by rw [hneg]; abel
        exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hya.symm ▸ hy⟩,
          by rw [hya]⟩
  exact (Finset.card_le_card hsub).trans_lt (Finset.card_image_le.trans_lt hScard)

/-- Failure of the two-distance conclusion makes any two positive occurring
classes with at most one edge per vertex numerically equal. -/
theorem sparse_lengths_eq_of_not_two (X : Finset Plane) (hnot : ¬TwoSparseDistances X)
    (d e : ℝ) (hd : 0 < d) (he : 0 < e)
    (hdmem : 1 ≤ multiplicity X d) (hemem : 1 ≤ multiplicity X e)
    (hdcount : multiplicity X d ≤ X.card) (hecount : multiplicity X e ≤ X.card) :
    d = e := by
  by_contra hne
  exact hnot ⟨d, e, hd, he, hne, hdmem, hdcount, hemem, hecount⟩

/-- Assuming the general planar diameter bound, failure of the two-distance
conclusion forces every sparse positive occurring length to be the diameter. -/
theorem sparse_is_diameter_of_not_two (X : Finset Plane) (hcard : 2 ≤ X.card)
    (hnot : ¬TwoSparseDistances X)
    (hdiam : multiplicity X (Metric.diam (X : Set Plane)) ≤ X.card)
    (d : ℝ) (hd : 0 < d) (hdmem : 1 ≤ multiplicity X d)
    (hdcount : multiplicity X d ≤ X.card) :
    ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ d := by
  have hX : X.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha, b, hb, hab⟩ := exists_diameter_pair X hX
  have hDpos : 0 < Metric.diam (X : Set Plane) := diam_pos X hcard
  have hne : a ≠ b := by
    intro heq
    rw [heq, dist_self] at hab
    linarith
  have hDmem : 1 ≤ multiplicity X (Metric.diam (X : Set Plane)) := by
    rw [← hab]
    exact (RationalRankThreeReflection.pair_occurs X a b ha hb hne).2
  have heq := sparse_lengths_eq_of_not_two X hnot d (Metric.diam (X : Set Plane))
    hd hDpos hdmem hDmem hdcount hdiam
  intro x hx y hy
  rw [heq]
  exact Metric.dist_le_diam_of_mem X.finite_toSet.isBounded hx hy

/-- The original unordered multiplicity of an occurring rational displacement
class is strictly below the coordinate vertex count when all its partners are antipodal. -/
theorem multiplicity_lt_card_of_collision_free
    (B : Q3 →ₗ[ℚ] Plane) (hB : Function.Injective B) (X : Finset Q3)
    (a b : Q3) (ha : a ∈ X) (hb : b ∈ X) (hne : a ≠ b)
    (hfree : ∀ x ∈ X, ∀ y ∈ X, ‖B (x - y)‖ = ‖B (a - b)‖ →
      x - y = a - b ∨ x - y = -(a - b)) :
    multiplicity (X.image B) ‖B (a - b)‖ < X.card := by
  classical
  have hv : B (a - b) ≠ 0 := by
    intro hz
    exact hne (sub_eq_zero.mp (hB (hz.trans B.map_zero.symm)))
  have hbound := multiplicity_lt_card_of_fixed_displacement (X.image B)
    ⟨B a, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩ (B (a - b)) hv ‖B (a - b)‖ ?_
  · simpa only [Finset.card_image_of_injective X hB] using hbound
  · intro p hp q hq hpq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hq
    have heq : ‖B (x - y)‖ = ‖B (a - b)‖ := by
      simpa only [dist_eq_norm, ← map_sub] using hpq
    rcases hfree x hx y hy heq with hpos | hneg
    · exact Or.inl (by rw [← map_sub, hpos])
    · exact Or.inr (by rw [← map_sub, hneg, map_neg])

/-- The standing-negation sparse-to-diameter implication in the exact coordinate
interface used by the diagonal and mixed consumers. Only the separate general
diameter graph bound is an upstream premise. -/
theorem coordinate_sparse_is_diameter
    (B : Q3 →ₗ[ℚ] Plane) (hB : Function.Injective B) (X : Finset Q3)
    (hcard : 2 ≤ X.card) (hnot : ¬TwoSparseDistances (X.image B))
    (hdiam : multiplicity (X.image B) (Metric.diam (X.image B : Set Plane)) ≤ X.card)
    (a b : Q3) (ha : a ∈ X) (hb : b ∈ X) (hne : a ≠ b)
    (hcount : multiplicity (X.image B) ‖B (a - b)‖ ≤ X.card) :
    ∀ x ∈ X, ∀ y ∈ X, ‖B (x - y)‖ ≤ ‖B (a - b)‖ := by
  classical
  have hcardeq : (X.image B).card = X.card := Finset.card_image_of_injective X hB
  have hane : B a ≠ B b := fun heq => hne (hB heq)
  obtain ⟨hd, hm⟩ := RationalRankThreeReflection.pair_occurs (X.image B) (B a) (B b)
    (Finset.mem_image.mpr ⟨a, ha, rfl⟩) (Finset.mem_image.mpr ⟨b, hb, rfl⟩) hane
  simp only [dist_eq_norm, ← map_sub] at hd hm
  have hmax := sparse_is_diameter_of_not_two (X.image B) (hcardeq.symm ▸ hcard)
    hnot (hcardeq.symm ▸ hdiam) ‖B (a - b)‖ hd hm (hcardeq.symm ▸ hcount)
  intro x hx y hy
  simpa only [dist_eq_norm, ← map_sub] using hmax (B x)
    (Finset.mem_image.mpr ⟨x, hx, rfl⟩) (B y) (Finset.mem_image.mpr ⟨y, hy, rfl⟩)

end Erdos132.RationalRankThreeNegation
