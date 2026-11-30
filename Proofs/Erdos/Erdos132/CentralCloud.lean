module

public import Erdos.Erdos132.TwoInteriorCircle
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

public section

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

open scoped BigOperators

/-- The centered inner product gives the squared chord length. -/
private theorem centered_chord (O x y : Plane) (R : ℝ)
    (hx : dist x O = R) (hy : dist y O = R) :
    dist x y ^ 2 = 2 * R ^ 2 - 2 * inner ℝ (x - O) (y - O) := by
  have hv : (x - O) - (y - O) = x - y := by abel
  have he := real_inner_sub_sub_self (x - O) (y - O)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, hv, ← dist_eq_norm, ← dist_eq_norm,
    ← dist_eq_norm, hx, hy] at he
  linarith

/-- Carathéodory supplies at most three distinct support points with positive weights. -/
private theorem small_support (H : Finset Plane) (O : Plane)
    (hh : O ∈ convexHull ℝ (H : Set Plane)) :
    ∃ (ι : Type) (_ : Fintype ι) (z : ι → Plane) (w : ι → ℝ),
      (∀ i, z i ∈ H) ∧ Function.Injective z ∧ Fintype.card ι ≤ 3 ∧
      (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • (z i - O) = 0 := by
  obtain ⟨ι, fi, z, w, hz, hi, hw, hs, he⟩ := eq_pos_convex_span_of_mem_convexHull hh
  letI := fi
  refine ⟨ι, fi, z, w, fun i => hz ⟨i, rfl⟩, hi.injective, ?_, hw, hs, ?_⟩
  · have hc := hi.card_le_finrank_succ
    have hd := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
    have hp : Module.finrank ℝ Plane = 2 := by simp [finrank_euclideanSpace]
    omega
  · simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hs, one_smul, he,
      sub_self]


/-- Two positive radial vectors averaging to the center are antipodal. -/
private theorem two_weight_antipodal (O a b : Plane) (R α β : ℝ)
    (hR : 0 < R) (ha : dist a O = R) (hb : dist b O = R)
    (hα : 0 < α) (hβ : 0 < β) (hs : α + β = 1)
    (he : α • (a - O) + β • (b - O) = 0) : a + b = (2 : ℝ) • O := by
  have hv : α • (a - O) = -(β • (b - O)) := eq_neg_of_add_eq_zero_left he
  have hn := congrArg norm hv
  simp only [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos hα, abs_of_pos hβ,
    ← dist_eq_norm, ha, hb] at hn
  have hab : α = β := by nlinarith
  have hhalf : α = 1 / 2 := by linarith
  rw [← hab, hhalf] at he
  have he' : a - O + (b - O) = 0 := by
    have hh : (1 / 2 : ℝ) • (a - O + (b - O)) = 0 := by
      simpa only [smul_add] using he
    exact (smul_eq_zero.mp hh).resolve_left (by norm_num)
  calc
    a + b = (a - O + (b - O)) + (2 : ℝ) • O := by module
    _ = (2 : ℝ) • O := by rw [he', zero_add]

/-- Without antipodes, a positive support of size at most three has exactly three points. -/
private theorem support_card_three {ι : Type} [Fintype ι]
    (H : Finset Plane) (O : Plane) (R : ℝ) (hR : 0 < R)
    (hcircle : ∀ x ∈ H, dist x O = R)
    (hna : ∀ a ∈ H, ∀ b ∈ H, a + b ≠ (2 : ℝ) • O)
    (z : ι → Plane) (w : ι → ℝ) (hz : ∀ i, z i ∈ H)
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (he : ∑ i, w i • (z i - O) = 0) (hc : Fintype.card ι ≤ 3) :
    Fintype.card ι = 3 := by
  classical
  have hn : (Finset.univ : Finset ι).Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty] at hs
    norm_num at hs
  by_contra hthree
  have hle : (Finset.univ : Finset ι).card ≤ 2 := by simpa using (show Fintype.card ι ≤ 2 by omega)
  by_cases htwo : (Finset.univ : Finset ι).card = 2
  · obtain ⟨i, j, hij, hu⟩ := Finset.card_eq_two.mp htwo
    rw [hu, Finset.sum_pair hij] at hs he
    exact hna (z i) (hz i) (z j) (hz j)
      (two_weight_antipodal O (z i) (z j) R (w i) (w j) hR
        (hcircle _ (hz i)) (hcircle _ (hz j)) (hw i) (hw j) hs he)
  · have hone : (Finset.univ : Finset ι).card = 1 := by
      have hp := Finset.card_pos.mpr hn
      omega
    obtain ⟨i, hu⟩ := Finset.card_eq_one.mp hone
    rw [hu, Finset.sum_singleton] at hs he
    rw [hs, one_smul, sub_eq_zero] at he
    have hh := hcircle _ (hz i)
    rw [he, dist_self] at hh
    linarith

/-- Every circle point has a long chord to a positive three-point support. -/
private theorem support_long {ι : Type} [Fintype ι]
    (H : Finset Plane) (O : Plane) (R : ℝ) (hR : 0 < R)
    (hcircle : ∀ x ∈ H, dist x O = R)
    (z : ι → Plane) (w : ι → ℝ) (hz : ∀ i, z i ∈ H)
    (hi : Function.Injective z) (hw : ∀ i, 0 < w i)
    (he : ∑ i, w i • (z i - O) = 0) (hc : Fintype.card ι = 3)
    (P : Plane) (hP : P ∈ H) : ∃ i, 2 * R ^ 2 < dist P (z i) ^ 2 := by
  classical
  have hPO : P ≠ O := by
    intro h
    have hh := hcircle P hP
    rw [h, dist_self] at hh
    linarith
  by_contra hn
  push Not at hn
  have hnon : ∀ i, 0 ≤ inner ℝ (P - O) (z i - O) := by
    intro i
    have hh := centered_chord O P (z i) R (hcircle P hP) (hcircle _ (hz i))
    linarith [hn i]
  have hsum : ∑ i, w i * inner ℝ (P - O) (z i - O) = 0 := by
    have hh := congrArg (fun v : Plane => inner ℝ (P - O) v) he
    simpa only [inner_sum, inner_smul_right, inner_zero_right] using hh
  have hzero : ∀ i, inner ℝ (P - O) (z i - O) = 0 := by
    have hh := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ (Finset.univ : Finset ι)) => mul_nonneg (hw i).le (hnon i))).mp hsum
    intro i
    exact (mul_eq_zero.mp (hh i (Finset.mem_univ i))).resolve_left (ne_of_gt (hw i))
  obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hsub : Finset.univ.image z ⊆ H.filter (fun x => dist x P = dist (z i) P) := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_filter.mpr ⟨hz j, ?_⟩
    have hj := centered_chord O P (z j) R (hcircle P hP) (hcircle _ (hz j))
    have hi' := centered_chord O P (z i) R (hcircle P hP) (hcircle _ (hz i))
    rw [hzero j] at hj
    rw [hzero i] at hi'
    rw [dist_comm (z j) P, dist_comm (z i) P]
    nlinarith [(dist_nonneg : 0 ≤ dist P (z i)), (dist_nonneg : 0 ≤ dist P (z j))]
  have hbound := (Finset.card_le_card hsub).trans
    (radial_card_le_two H O P R (dist (z i) P) hcircle hPO)
  rw [Finset.card_image_of_injective _ hi, Finset.card_univ, hc] at hbound
  omega

/-- If the long length is unique and antipodes occur, there are at most four points. -/
private theorem antipodal_unique_long_card_le_four (H : Finset Plane) (O a b : Plane)
    (R t : ℝ) (hR : 0 < R) (hcircle : ∀ x ∈ H, dist x O = R)
    (ha : a ∈ H) (hb : b ∈ H) (hab : a + b = (2 : ℝ) • O)
    (hu : ∀ x ∈ H, ∀ y ∈ H, 2 * R ^ 2 < dist x y ^ 2 → dist x y = t) :
    H.card ≤ 4 := by
  classical
  have hd := antipodal_dist O a b R (hcircle a ha) hab
  have ht : t = 2 * R := by
    have hh := hu a ha b hb (by rw [hd]; nlinarith [sq_pos_of_pos hR])
    linarith
  have hsub : H ⊆ {a, b} ∪ H.filter (fun x => dist x a = Real.sqrt (2 * R ^ 2)) := by
    intro x hx
    by_cases hxa : x = a
    · simp [hxa]
    by_cases hxb : x = b
    · simp [hxb]
    have hs := antipodal_sq_sum O a b x R (hcircle a ha) (hcircle x hx) hab
    have hpa := dist_pos.mpr hxa
    have hpb := dist_pos.mpr hxb
    have hsa : dist x a ^ 2 ≤ 2 * R ^ 2 := by
      by_contra hn
      have he := hu x hx a ha (lt_of_not_ge hn)
      rw [ht] at he
      nlinarith [sq_pos_of_pos hpb]
    have hsb : dist x b ^ 2 ≤ 2 * R ^ 2 := by
      by_contra hn
      have he := hu x hx b hb (lt_of_not_ge hn)
      rw [ht] at he
      nlinarith [sq_pos_of_pos hpa]
    have he : dist x a = Real.sqrt (2 * R ^ 2) := by
      have hsqrt := Real.sq_sqrt (by positivity : 0 ≤ 2 * R ^ 2)
      have hnon := Real.sqrt_nonneg (2 * R ^ 2)
      nlinarith
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, he⟩)
  have haO : a ≠ O := by
    intro hh
    have he := hcircle a ha
    rw [hh, dist_self] at he
    linarith
  have hcap := radial_card_le_two H O a R (Real.sqrt (2 * R ^ 2)) hcircle haO
  have hcount := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hpair : ({a, b} : Finset Plane).card ≤ 2 := Finset.card_le_two
  omega

/-- Three radial fibers of size at most two cover at most five points when two overlap. -/
private theorem triangle_cover_card_le_five (H : Finset Plane) (O a b c : Plane)
    (R t : ℝ) (hcircle : ∀ x ∈ H, dist x O = R)
    (haO : a ≠ O) (hbO : b ≠ O) (hcO : c ≠ O)
    (hb : b ∈ H) (hba : dist b a = t) (hbc : dist b c = t)
    (hcover : ∀ x ∈ H, dist x a = t ∨ dist x b = t ∨ dist x c = t) :
    H.card ≤ 5 := by
  classical
  let A := H.filter (fun x => dist x a = t)
  let B := H.filter (fun x => dist x b = t)
  let C := H.filter (fun x => dist x c = t)
  have hA : A.card ≤ 2 := radial_card_le_two H O a R t hcircle haO
  have hB : B.card ≤ 2 := radial_card_le_two H O b R t hcircle hbO
  have hC : C.card ≤ 2 := radial_card_le_two H O c R t hcircle hcO
  have hi : 1 ≤ (A ∩ C).card := Finset.card_pos.mpr
    ⟨b, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hb, hba⟩,
      Finset.mem_filter.mpr ⟨hb, hbc⟩⟩⟩
  have hsub : H ⊆ (A ∪ C) ∪ B := by
    intro x hx
    rcases hcover x hx with hd | hd | hd
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hd⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hd⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hd⟩))
  have he := Finset.card_union_add_card_inter A C
  have hbnd := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

/-- A centered cyclic set with at most one long numerical chord length has at most five points. -/
private theorem unique_long_card_le_five (H : Finset Plane) (O : Plane) (R t : ℝ)
    (hR : 0 < R) (hcircle : ∀ x ∈ H, dist x O = R)
    (hh : O ∈ convexHull ℝ (H : Set Plane))
    (hu : ∀ x ∈ H, ∀ y ∈ H, 2 * R ^ 2 < dist x y ^ 2 → dist x y = t) :
    H.card ≤ 5 := by
  classical
  by_cases ha : ∃ a ∈ H, ∃ b ∈ H, a + b = (2 : ℝ) • O
  · obtain ⟨a, ha, b, hb, hab⟩ := ha
    exact (antipodal_unique_long_card_le_four H O a b R t hR hcircle ha hb hab hu).trans (by omega)
  push Not at ha
  obtain ⟨ι, fi, z, w, hz, hi, hcard, hw, hs, he⟩ := small_support H O hh
  letI := fi
  have hthree := support_card_three H O R hR hcircle ha z w hz hw hs he hcard
  have hlong := support_long H O R hR hcircle z w hz hi hw he hthree
  have huniv : (Finset.univ : Finset ι).card = 3 := by simpa using hthree
  obtain ⟨i, j, k, _hij, _hik, _hjk, huniv⟩ := Finset.card_eq_three.mp huniv
  have hcover : ∀ x ∈ H, dist x (z i) = t ∨ dist x (z j) = t ∨ dist x (z k) = t := by
    intro x hx
    obtain ⟨l, hl⟩ := hlong x hx
    have hmem : l ∈ ({i, j, k} : Finset ι) := huniv ▸ Finset.mem_univ l
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hh | hh | hh
    · rw [hh] at hl
      exact Or.inl (hu x hx _ (hz i) hl)
    · rw [hh] at hl
      exact Or.inr (Or.inl (hu x hx _ (hz j) hl))
    · rw [hh] at hl
      exact Or.inr (Or.inr (hu x hx _ (hz k) hl))
  have ht : 0 < t := by
    obtain ⟨l, hl⟩ := hlong (z i) (hz i)
    have hd := hu _ (hz i) _ (hz l) hl
    have hp : 0 < dist (z i) (z l) := by
      nlinarith [sq_nonneg R, (dist_nonneg : 0 ≤ dist (z i) (z l))]
    linarith
  have hne : ∀ l, z l ≠ O := by
    intro l hh
    have hc := hcircle _ (hz l)
    rw [hh, dist_self] at hc
    linarith
  have hai : dist (z i) (z j) = t ∨ dist (z i) (z k) = t := by
    have hc := hcover (z i) (hz i)
    simpa only [dist_self, (ne_of_gt ht).symm, false_or] using hc
  have hbj : dist (z j) (z i) = t ∨ dist (z j) (z k) = t := by
    have hc := hcover (z j) (hz j)
    simpa only [dist_self, (ne_of_gt ht).symm, false_or, or_false] using hc
  have hck : dist (z k) (z i) = t ∨ dist (z k) (z j) = t := by
    have hc := hcover (z k) (hz k)
    simpa only [dist_self, (ne_of_gt ht).symm, or_false] using hc
  by_cases hab : dist (z i) (z j) = t
  · by_cases hac : dist (z i) (z k) = t
    · apply triangle_cover_card_le_five H O (z j) (z i) (z k) R t hcircle
        (hne j) (hne i) (hne k) (hz i) hab hac
      intro x hx
      rcases hcover x hx with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · have hkc : dist (z k) (z j) = t := hck.resolve_left (by simpa only [dist_comm] using hac)
      exact triangle_cover_card_le_five H O (z i) (z j) (z k) R t hcircle
        (hne i) (hne j) (hne k) (hz j)
        (by simpa only [dist_comm] using hab) (by simpa only [dist_comm] using hkc) hcover
  · have hac := hai.resolve_left hab
    have hbc := hbj.resolve_left (by simpa only [dist_comm] using hab)
    apply triangle_cover_card_le_five H O (z i) (z k) (z j) R t hcircle
      (hne i) (hne k) (hne j) (hz k)
      (by simpa only [dist_comm] using hac) (by simpa only [dist_comm] using hbc)
    intro x hx
    rcases hcover x hx with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)

/-- Six or more points on a positive-radius circle whose convex hull contains its center
realize two numerically distinct positive chord lengths with squared length above twice
the squared radius. Each length is witnessed by endpoints in the circle set. -/
theorem six_circle_two_long_chords (H : Finset Plane) (O : Plane) (R : ℝ)
    (hR : 0 < R) (hcircle : ∀ x ∈ H, dist x O = R) (hcard : 6 ≤ H.card)
    (hh : O ∈ convexHull ℝ (H : Set Plane)) :
    ∃ d₁ d₂ : ℝ, d₁ ≠ d₂ ∧ 0 < d₁ ∧ 0 < d₂ ∧
      2 * R ^ 2 < d₁ ^ 2 ∧ 2 * R ^ 2 < d₂ ^ 2 ∧
      (∃ x ∈ H, ∃ y ∈ H, x ≠ y ∧ dist x y = d₁) ∧
      (∃ x ∈ H, ∃ y ∈ H, x ≠ y ∧ dist x y = d₂) := by
  classical
  have hex : ∃ x ∈ H, ∃ y ∈ H, 2 * R ^ 2 < dist x y ^ 2 := by
    by_contra hn
    push Not at hn
    have hb := unique_long_card_le_five H O R 0 hR hcircle hh (by
      intro x hx y hy hl
      exact False.elim (not_lt_of_ge (hn x hx y hy) hl))
    omega
  obtain ⟨x, hx, y, hy, hl⟩ := hex
  have hex' : ∃ u ∈ H, ∃ v ∈ H,
      2 * R ^ 2 < dist u v ^ 2 ∧ dist u v ≠ dist x y := by
    by_contra hn
    push Not at hn
    have hb := unique_long_card_le_five H O R (dist x y) hR hcircle hh hn
    omega
  obtain ⟨u, hu, v, hv, hl', hne⟩ := hex'
  have hp : 0 < dist x y := by
    nlinarith [sq_nonneg R, (dist_nonneg : 0 ≤ dist x y)]
  have hp' : 0 < dist u v := by
    nlinarith [sq_nonneg R, (dist_nonneg : 0 ≤ dist u v)]
  exact ⟨dist x y, dist u v, hne.symm, hp, hp', hl, hl',
    ⟨x, hx, y, hy, dist_pos.mp hp, rfl⟩, ⟨u, hu, v, hv, dist_pos.mp hp', rfl⟩⟩

/-- A circle with at least six points surrounding its center, augmented by any finite
cloud in the sufficiently small concentric disk, realizes two distinct positive distances
with unordered-pair multiplicities between one and the total cardinality. Both distances
are witnessed already by outer points; no antipodal or cloud-cardinality condition is used. -/
theorem six_circle_central_cloud_two_good_distances (H I : Finset Plane) (O : Plane)
    (R r : ℝ) (hR : 0 < R) (hr : 0 ≤ r)
    (hsmall : (R + r) ^ 2 < 2 * R ^ 2)
    (hcircle : ∀ x ∈ H, dist x O = R) (hcard : 6 ≤ H.card)
    (hh : O ∈ convexHull ℝ (H : Set Plane))
    (hcloud : ∀ p ∈ I, dist p O ≤ r) :
    ∃ d₁ d₂ : ℝ, d₁ ≠ d₂ ∧ 0 < d₁ ∧ 0 < d₂ ∧
      2 * R ^ 2 < d₁ ^ 2 ∧ 2 * R ^ 2 < d₂ ^ 2 ∧
      (∃ x ∈ H ∪ I, ∃ y ∈ H ∪ I, x ≠ y ∧ dist x y = d₁) ∧
      (∃ x ∈ H ∪ I, ∃ y ∈ H ∪ I, x ≠ y ∧ dist x y = d₂) ∧
      1 ≤ multiplicity (H ∪ I) d₁ ∧ multiplicity (H ∪ I) d₁ ≤ (H ∪ I).card ∧
      1 ≤ multiplicity (H ∪ I) d₂ ∧ multiplicity (H ∪ I) d₂ ≤ (H ∪ I).card := by
  classical
  obtain ⟨d₁, d₂, hne, hp₁, hp₂, hl₁, hl₂, hw₁, hw₂⟩ :=
    six_circle_two_long_chords H O R hR hcircle hcard hh
  have hrR : r ≤ R := by nlinarith [sq_nonneg r]
  have hcapacity : ∀ d : ℝ, 0 < d → 2 * R ^ 2 < d ^ 2 →
      multiplicity (H ∪ I) d ≤ (H ∪ I).card := by
    intro d hp hl
    have hthreshold : R + r < d := by nlinarith
    rw [long_multiplicity_eq H I O R r d hcircle hcloud hrR hthreshold]
    exact (chord_capacity H O R d hR hcircle).trans
      (Finset.card_le_card Finset.subset_union_left)
  obtain ⟨x, hx, y, hy, hxy, hd₁⟩ := hw₁
  obtain ⟨u, hu, v, hv, huv, hd₂⟩ := hw₂
  have hxX : x ∈ H ∪ I := Finset.mem_union_left I hx
  have hyX : y ∈ H ∪ I := Finset.mem_union_left I hy
  have huX : u ∈ H ∪ I := Finset.mem_union_left I hu
  have hvX : v ∈ H ∪ I := Finset.mem_union_left I hv
  exact ⟨d₁, d₂, hne, hp₁, hp₂, hl₁, hl₂,
    ⟨x, hxX, y, hyX, hxy, hd₁⟩, ⟨u, huX, v, hvX, huv, hd₂⟩,
    multiplicity_pos_of_pair _ x y d₁ hxX hyX hp₁ hd₁, hcapacity d₁ hp₁ hl₁,
    multiplicity_pos_of_pair _ u v d₂ huX hvX hp₂ hd₂, hcapacity d₂ hp₂ hl₂⟩

/-- Six distinct rational unit vectors and a nonempty radius-one-quarter central cloud
jointly satisfy the hypotheses of the six-circle lemma and its cloud consumer. -/
theorem six_circle_cloud_hypotheses_satisfiable :
    ∃ (H I : Finset Plane) (O : Plane) (R r : ℝ),
      0 < R ∧ 0 ≤ r ∧ (R + r) ^ 2 < 2 * R ^ 2 ∧
      (∀ x ∈ H, dist x O = R) ∧ 6 ≤ H.card ∧
      O ∈ convexHull ℝ (H : Set Plane) ∧
      (∀ p ∈ I, dist p O ≤ r) ∧ I.Nonempty := by
  classical
  let u : Plane := EuclideanSpace.single 0 1
  let v : Plane := EuclideanSpace.single 1 1
  let w : Plane := EuclideanSpace.single 0 (3/5) + EuclideanSpace.single 1 (4/5)
  let f : Fin 6 → Plane := ![u, -u, v, -v, w, -w]
  let H : Finset Plane := Finset.univ.image f
  have hf : Function.Injective f := by
    intro i j he
    have hp := congrArg (fun x : Plane => (x 0, x 1)) he
    fin_cases i <;> fin_cases j <;>
      norm_num [f, u, v, w, EuclideanSpace.single, PiLp.single_apply, Prod.mk.injEq] at hp
    all_goals rfl
  have hcircle : ∀ x ∈ H, dist x (0 : Plane) = 1 := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    fin_cases i <;> norm_num [f, u, v, w, dist_eq_norm,
      EuclideanSpace.norm_eq, Fin.sum_univ_two, EuclideanSpace.single, PiLp.single_apply]
  have hu : u ∈ H := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
  have hnu : -u ∈ H := Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
  have hh : (0 : Plane) ∈ convexHull ℝ (H : Set Plane) := by
    apply segment_subset_convexHull hu hnu
    rw [segment_eq_image]
    refine ⟨(1/2 : ℝ), by norm_num, ?_⟩
    norm_num
  refine ⟨H, {0}, 0, 1, 1/4, by norm_num, by norm_num, by norm_num,
    hcircle, ?_, hh, ?_, by simp⟩
  · rw [Finset.card_image_of_injective _ hf]
    norm_num
  · intro p hp
    have hp0 : p = 0 := Finset.mem_singleton.mp hp
    subst p
    norm_num

end Erdos132.CentralCloud

