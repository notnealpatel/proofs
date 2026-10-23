import Erdos.Erdos132.TwoInteriorCircle

set_option autoImplicit false

namespace Erdos132.CentralCloud

open TwoInteriorCircle

/-- The two squared distances to antipodal circle points sum to four radius squares. -/
theorem antipodal_sq_sum (O a b x : Plane) (R : ℝ) (ha : dist a O = R)
    (hx : dist x O = R) (hab : a + b = (2 : ℝ) • O) :
    dist x a ^ 2 + dist x b ^ 2 = 4 * R ^ 2 := by
  have hb' : b = (2 : ℝ) • O - a := by
    apply eq_sub_iff_add_eq.mpr
    simpa only [add_comm] using hab
  have hb : (x - O) + (a - O) = x - b := by
    rw [hb']
    module
  have hd : (x - O) - (a - O) = x - a := by abel
  have hp := parallelogram_law_with_norm ℝ (x - O) (a - O)
  rw [hb, hd, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm,
    hx, ha] at hp
  nlinarith

/-- Antipodal circle points are exactly two radii apart. -/
theorem antipodal_dist (O a b : Plane) (R : ℝ)
    (ha : dist a O = R) (hab : a + b = (2 : ℝ) • O) :
    dist a b = 2 * R := by
  have hb : b = (2 : ℝ) • O - a := by
    apply eq_sub_iff_add_eq.mpr
    simpa only [add_comm] using hab
  have hv : a - b = (2 : ℝ) • (a - O) := by
    rw [hb]
    module
  rw [dist_eq_norm, hv, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    ← dist_eq_norm, ha]

/-- Above the radius-plus-cloud-radius threshold, adjoining the cloud creates no pairs. -/
theorem long_pair_filter_eq (H I : Finset Plane) (O : Plane) (R r t : ℝ)
    (hcircle : ∀ h ∈ H, dist h O = R) (hcloud : ∀ p ∈ I, dist p O ≤ r)
    (hrR : r ≤ R) (ht : R + r < t) :
    ((pairs (H ∪ I)).filter fun e => pairDist e = t) =
      ((pairs H).filter fun e => pairDist e = t) := by
  classical
  have hbound : ∀ x ∈ H ∪ I, dist x O ≤ R := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (hcircle x hx).le
    · exact (hcloud x hx).trans hrR
  have hexclude : ∀ x ∈ H ∪ I, ∀ y ∈ I, dist x y < t := by
    intro x hx y hy
    calc
      dist x y ≤ dist x O + dist y O := dist_triangle_right x y O
      _ ≤ R + r := add_le_add (hbound x hx) (hcloud y hy)
      _ < t := ht
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Finset.mem_filter, mk_mem_pairs, pairDist_mk]
    constructor
    · rintro ⟨⟨hx, hy, hxy⟩, hd⟩
      have hxH : x ∈ H := by
        rcases Finset.mem_union.mp hx with hxH | hxI
        · exact hxH
        · have hh := hexclude y hy x hxI
          rw [dist_comm, hd] at hh
          exact False.elim (lt_irrefl t hh)
      have hyH : y ∈ H := by
        rcases Finset.mem_union.mp hy with hyH | hyI
        · exact hyH
        · exact False.elim (not_lt_of_ge hd.ge (hexclude x hx y hyI))
      exact ⟨⟨hxH, hyH, hxy⟩, hd⟩
    · rintro ⟨⟨hx, hy, hxy⟩, hd⟩
      exact ⟨⟨Finset.mem_union_left I hx, Finset.mem_union_left I hy, hxy⟩, hd⟩

/-- Long-distance multiplicities are unchanged by adjoining a sufficiently central cloud. -/
theorem long_multiplicity_eq (H I : Finset Plane) (O : Plane) (R r t : ℝ)
    (hcircle : ∀ h ∈ H, dist h O = R) (hcloud : ∀ p ∈ I, dist p O ≤ r)
    (hrR : r ≤ R) (ht : R + r < t) :
    multiplicity (H ∪ I) t = multiplicity H t := by
  classical
  unfold TwoInteriorCircle.multiplicity
  rw [long_pair_filter_eq H I O R r t hcircle hcloud hrR ht]

/-- A realized positive distance has positive unordered-pair multiplicity. -/
theorem multiplicity_pos_of_pair (X : Finset Plane) (x y : Plane) (t : ℝ)
    (hx : x ∈ X) (hy : y ∈ X) (ht : 0 < t) (hxy : dist x y = t) :
    1 ≤ multiplicity X t := by
  classical
  have hne : x ≠ y := dist_pos.mp (hxy ▸ ht)
  exact Finset.card_pos.mpr ⟨s(x, y), Finset.mem_filter.mpr
    ⟨(mk_mem_pairs X x y).mpr ⟨hx, hy, hne⟩, hxy⟩⟩

/-- Three circle points including an antipodal pair yield an occurring chord strictly
between the cloud threshold and the diameter. -/
theorem exists_long_chord (H : Finset Plane) (O a b : Plane) (R r : ℝ)
    (hR : 0 < R) (hr : 0 ≤ r) (hsmall : (R + r) ^ 2 < 2 * R ^ 2)
    (hcircle : ∀ h ∈ H, dist h O = R) (hcard : 3 ≤ H.card)
    (ha : a ∈ H) (hb : b ∈ H) (hab : a + b = (2 : ℝ) • O) :
    ∃ x ∈ H, ∃ y ∈ H, R + r < dist x y ∧ dist x y < 2 * R := by
  classical
  obtain ⟨x, hx, hxa, hxb⟩ : ∃ x ∈ H, x ≠ a ∧ x ≠ b := by
    by_contra h
    push Not at h
    have hsub : H ⊆ {a, b} := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hxa : x = a
      · exact Or.inl hxa
      · exact Or.inr (h x hx hxa)
    have hle := (Finset.card_le_card hsub).trans Finset.card_le_two
    omega
  have hsum := antipodal_sq_sum O a b x R (hcircle a ha) (hcircle x hx) hab
  have hxa_pos : 0 < dist x a := dist_pos.mpr hxa
  have hxb_pos : 0 < dist x b := dist_pos.mpr hxb
  have hxa_lt : dist x a < 2 * R := by nlinarith [sq_nonneg (dist x a - 2 * R)]
  have hxb_lt : dist x b < 2 * R := by nlinarith [sq_nonneg (dist x b - 2 * R)]
  by_cases horder : dist x a ≤ dist x b
  · refine ⟨x, hx, b, hb, ?_, hxb_lt⟩
    have hsq : dist x a ^ 2 ≤ dist x b ^ 2 := by nlinarith
    nlinarith
  · refine ⟨x, hx, a, ha, ?_, hxa_lt⟩
    have hsq : dist x b ^ 2 ≤ dist x a ^ 2 := by nlinarith
    nlinarith

/-- A finite circle with an antipodal pair, augmented by any finite cloud in the
small central disk, has diameter two radii and two distinct occurring distances
whose unordered-pair multiplicities lie between one and the total number of points.
The non-diameter distance is witnessed by an actual pair of outer points. -/
theorem central_cloud_two_good_distances (H I : Finset Plane) (O a b : Plane)
    (R r : ℝ) (hR : 0 < R) (hr : 0 ≤ r)
    (hsmall : (R + r) ^ 2 < 2 * R ^ 2)
    (hcircle : ∀ h ∈ H, dist h O = R) (hcard : 3 ≤ H.card)
    (ha : a ∈ H) (hb : b ∈ H) (hab : a + b = (2 : ℝ) • O)
    (hcloud : ∀ p ∈ I, dist p O ≤ r) :
    Metric.diam ((H ∪ I : Finset Plane) : Set Plane) = 2 * R ∧
      (∃ d : ℝ, 0 < d ∧ d < 2 * R ∧
        (∃ x ∈ H ∪ I, ∃ y ∈ H ∪ I, x ≠ y ∧ dist x y = d) ∧
        1 ≤ multiplicity (H ∪ I) d ∧ multiplicity (H ∪ I) d ≤ (H ∪ I).card) ∧
      1 ≤ multiplicity (H ∪ I) (2 * R) ∧
      multiplicity (H ∪ I) (2 * R) ≤ (H ∪ I).card := by
  classical
  have hrR : r < R := by nlinarith [sq_nonneg r]
  have habdist : dist a b = 2 * R := antipodal_dist O a b R (hcircle a ha) hab
  have haX : a ∈ H ∪ I := Finset.mem_union_left I ha
  have hbX : b ∈ H ∪ I := Finset.mem_union_left I hb
  have hbound : ∀ x ∈ H ∪ I, dist x O ≤ R := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (hcircle x hx).le
    · exact (hcloud x hx).trans hrR.le
  have hdiam : Metric.diam ((H ∪ I : Finset Plane) : Set Plane) = 2 * R := by
    apply le_antisymm
    · apply Metric.diam_le_of_forall_dist_le (by positivity)
      intro x hx y hy
      calc
        dist x y ≤ dist x O + dist y O := dist_triangle_right x y O
        _ ≤ R + R := add_le_add (hbound x hx) (hbound y hy)
        _ = 2 * R := by ring
    · rw [← habdist]
      exact Metric.dist_le_diam_of_mem (H ∪ I).finite_toSet.isBounded haX hbX
  have hcapacity : ∀ t : ℝ, R + r < t → multiplicity (H ∪ I) t ≤ (H ∪ I).card := by
    intro t ht
    rw [long_multiplicity_eq H I O R r t hcircle hcloud hrR.le ht]
    exact (chord_capacity H O R t hR hcircle).trans (Finset.card_le_card (Finset.subset_union_left))
  obtain ⟨x, hx, y, hy, hlong, hshort⟩ :=
    exists_long_chord H O a b R r hR hr hsmall hcircle hcard ha hb hab
  have hxX : x ∈ H ∪ I := Finset.mem_union_left I hx
  have hyX : y ∈ H ∪ I := Finset.mem_union_left I hy
  have hdpos : 0 < dist x y := by linarith
  refine ⟨hdiam, ⟨dist x y, hdpos, hshort, ?_, ?_, hcapacity _ hlong⟩, ?_, ?_⟩
  · exact ⟨x, hxX, y, hyX, dist_pos.mp hdpos, rfl⟩
  · exact multiplicity_pos_of_pair (H ∪ I) x y _ hxX hyX hdpos rfl
  · exact multiplicity_pos_of_pair (H ∪ I) a b _ haX hbX (by positivity) habdist
  · exact hcapacity _ (by linarith)

/-- The unit coordinate square and its center jointly satisfy all cloud hypotheses,
with positive cloud radius one quarter and a nonempty cloud. -/
theorem central_cloud_hypotheses_satisfiable : ∃ (H I : Finset Plane) (O a b : Plane) (R r : ℝ),
    0 < R ∧ 0 ≤ r ∧ (R + r) ^ 2 < 2 * R ^ 2 ∧
    (∀ h ∈ H, dist h O = R) ∧ 3 ≤ H.card ∧
    a ∈ H ∧ b ∈ H ∧ a + b = (2 : ℝ) • O ∧
    (∀ p ∈ I, dist p O ≤ r) ∧ I.Nonempty := by
  classical
  let u : Plane := EuclideanSpace.single 0 1
  let v : Plane := EuclideanSpace.single 1 1
  have huv : u ≠ v := by
    intro h
    have hh := congrArg (fun w : Plane => w 0) h
    norm_num [u, v, EuclideanSpace.single, PiLp.single_apply] at hh
  have hunv : u ≠ -v := by
    intro h
    have hh := congrArg (fun w : Plane => w 0) h
    norm_num [u, v, EuclideanSpace.single, PiLp.single_apply] at hh
  have hnu : u ≠ -u := by
    intro h
    have hh := congrArg (fun w : Plane => w 0) h
    norm_num [u, EuclideanSpace.single, PiLp.single_apply] at hh
  have hnv : v ≠ -v := by
    intro h
    have hh := congrArg (fun w : Plane => w 1) h
    norm_num [v, EuclideanSpace.single, PiLp.single_apply] at hh
  refine ⟨{u, -u, v, -v}, {0}, 0, u, -u, 1, 1/4, by norm_num,
    by norm_num, by norm_num, ?_, ?_, by simp, by simp, by simp, ?_, by simp⟩
  · intro h hh
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl | rfl | rfl <;> simp [u, v]
  · have hnuv : -u ≠ v := by
      intro h
      apply hunv
      simpa using congrArg Neg.neg h
    have hnunv : -u ≠ -v := by
      intro h
      apply huv
      simpa using congrArg Neg.neg h
    simp [hnu, huv, hunv, hnv, hnuv, hnunv]
  · intro p hp
    have hp0 : p = 0 := Finset.mem_singleton.mp hp
    subst p
    norm_num

end Erdos132.CentralCloud

