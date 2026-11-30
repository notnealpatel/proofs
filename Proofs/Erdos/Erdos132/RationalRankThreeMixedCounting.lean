module

public import Erdos.Erdos132.RationalRankThree
public import Erdos.Erdos132.RationalRankThreeMixed
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section

set_option autoImplicit false

open Erdos132.TwoInteriorCircle
open scoped RealInnerProductSpace

namespace Erdos132.RationalRankThreeMixedCounting

private theorem quadratic_fiber_card_le_two (T : Finset ℝ) (a b c : ℝ)
    (ha : 0 < a) (hT : ∀ t ∈ T, a * t * t + b * t + c = 0) :
    T.card ≤ 2 := by
  classical
  by_cases hp : ∃ s ∈ T, ∃ t ∈ T, s ≠ t
  · obtain ⟨s, hs, t, ht, hst⟩ := hp
    have hsum : a * (s + t) + b = 0 := by
      have hprod : (s - t) * (a * (s + t) + b) = 0 := by
        nlinarith [hT s hs, hT t ht]
      exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hst)
    have hsub : T ⊆ {s, t} := by
      intro u hu
      by_cases hus : u = s
      · simp [hus]
      · have hprod : (u - s) * (a * (u + s) + b) = 0 := by
          nlinarith [hT u hu, hT s hs]
        have hsum' := (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hus)
        have hut : u = t := by nlinarith
        simp [hut]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · have hone : T.card ≤ 1 := Finset.card_le_one.mpr (by
      intro s hs t ht
      by_contra hst
      exact hp ⟨s, hs, t, ht, hst⟩)
    omega

/-- A sphere meets any nonconstant real affine line in at most two points,
counted as actual points of a finite subset of the original plane. -/
theorem line_sphere_card_le_two (S : Finset Plane) (o v p : Plane) (r : ℝ)
    (hv : v ≠ 0) (hline : ∀ q ∈ S, ∃ t : ℝ, q = t • v + o)
    (hsphere : ∀ q ∈ S, dist q p = r) : S.card ≤ 2 := by
  classical
  choose f hf using hline
  let T := S.attach.image (fun q => f q.val q.property)
  have hcard : S.card = T.card := by
    rw [Finset.card_image_iff.mpr]
    · exact Finset.card_attach.symm
    · intro q hq w hw he
      apply Subtype.ext
      change f q.val q.property = f w.val w.property at he
      rw [hf q.val q.property, hf w.val w.property, he]
  rw [hcard]
  apply quadratic_fiber_card_le_two T ⟪v, v⟫ (2 * ⟪v, o - p⟫)
    (⟪o - p, o - p⟫ - r * r) (real_inner_self_pos.mpr hv)
  intro t ht
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
  have he := EuclideanGeometry.dist_smul_vadd_sq (f q.val q.property) v o p
  have hd : dist (f q.val q.property • v + o) p = r := by
    rw [← hf q.val q.property]
    exact hsphere q.val q.property
  change dist (f q.val q.property • v + o) p *
    dist (f q.val q.property • v + o) p = _ at he
  simp only [vsub_eq_sub] at he
  rw [hd] at he
  nlinarith

private theorem dist_line (o v : Plane) (s t : ℝ) :
    dist (s • v + o) (t • v + o) = |s - t| * ‖v‖ := by
  rw [dist_eq_norm]
  have he : s • v + o - (t • v + o) = (s - t) • v := by module
  rw [he, norm_smul, Real.norm_eq_abs]

/-- The extreme points of a nondegenerate closed line segment form its only
unordered pair at the segment's diameter. -/
theorem segment_diameter_pair_unique (o v : Plane) (L U : ℝ)
    (hv : v ≠ 0) (hLU : L < U) (x y : Plane)
    (hx : ∃ s : ℝ, L ≤ s ∧ s ≤ U ∧ x = s • v + o)
    (hy : ∃ t : ℝ, L ≤ t ∧ t ≤ U ∧ y = t • v + o)
    (hd : dist x y = dist (L • v + o) (U • v + o)) :
    s(x, y) = s(L • v + o, U • v + o) := by
  obtain ⟨s, hsL, hsU, rfl⟩ := hx
  obtain ⟨t, htL, htU, rfl⟩ := hy
  rw [dist_line, dist_line] at hd
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have habs : |s - t| = U - L := by
    rw [abs_of_neg (sub_neg.mpr hLU)] at hd
    nlinarith
  rcases (abs_eq (by linarith : 0 ≤ U - L)).mp habs with h | h
  · have hs : s = U := by linarith
    have ht : t = L := by linarith
    rw [hs, ht]
    exact Sym2.eq_swap
  · have hs : s = L := by linarith
    have ht : t = U := by linarith
    rw [hs, ht]

/-- If a core has one pair at a length, and each exceptional point has at most
two core neighbors at that length, the original unordered-pair multiplicity is
at most five. The exceptional edge is explicitly excluded. -/
theorem multiplicity_le_five_of_core (X Y : Finset Plane) (A B : Plane)
    (d : ℝ) (e : Sym2 Plane)
    (hcover : ∀ p ∈ X, p ∈ Y ∨ p = A ∨ p = B)
    (hcore : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → dist x y = d → s(x,y) = e)
    (hA : (Y.filter fun y => dist A y = d).card ≤ 2)
    (hB : (Y.filter fun y => dist B y = d).card ≤ 2)
    (hAB : dist A B ≠ d) : multiplicity X d ≤ 5 := by
  classical
  let SA := (Y.filter fun y => dist A y = d).image (fun y => s(A,y))
  let SB := (Y.filter fun y => dist B y = d).image (fun y => s(B,y))
  have hsub : ((pairs X).filter fun q => pairDist q = d) ⊆ {e} ∪ SA ∪ SB := by
    intro q hq
    induction q using Sym2.ind with
    | _ x y =>
      obtain ⟨hxy, hd⟩ := Finset.mem_filter.mp hq
      obtain ⟨hx, hy, hne⟩ := (mk_mem_pairs X x y).mp hxy
      change dist x y = d at hd
      have hstarA : ∀ z ∈ Y, dist A z = d → s(A,z) ∈ SA := by
        intro z hz hdist
        exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hdist⟩, rfl⟩
      have hstarB : ∀ z ∈ Y, dist B z = d → s(B,z) ∈ SB := by
        intro z hz hdist
        exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hdist⟩, rfl⟩
      rcases hcover x hx with hxY | rfl | rfl <;>
        rcases hcover y hy with hyY | rfl | rfl
      · simp [hcore x hxY y hyY hne hd]
      · have heA := hstarA x hxY (by simpa only [dist_comm] using hd)
        have heq : s(x,y) = s(y,x) := Sym2.eq_swap
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (heq ▸ heA))
      · have heB := hstarB x hxY (by simpa only [dist_comm] using hd)
        have heq : s(x,y) = s(y,x) := Sym2.eq_swap
        exact Finset.mem_union_right _ (heq ▸ heB)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hstarA y hyY hd))
      · exact False.elim (hne rfl)
      · exact False.elim (hAB hd)
      · exact Finset.mem_union_right _ (hstarB y hyY hd)
      · exact False.elim (hAB (by simpa only [dist_comm] using hd))
      · exact False.elim (hne rfl)
  have hc : multiplicity X d ≤ (1 + SA.card) + SB.card := by
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (by simpa using Finset.card_union_le ({e}) SA) _))
  have hcA : SA.card ≤ 2 := Finset.card_image_le.trans hA
  have hcB : SB.card ≤ 2 := Finset.card_image_le.trans hB
  omega

/-- A nondegenerate segment core and two additional points contribute at most
`1 + 2 + 2` unordered pairs at the core diameter, provided their mutual distance
differs from that diameter. All counting uses the original planar multiplicity. -/
theorem segment_core_multiplicity_le_five (X Y : Finset Plane) (A B o v : Plane)
    (L U : ℝ) (hv : v ≠ 0) (hLU : L < U)
    (hcover : ∀ p ∈ X, p ∈ Y ∨ p = A ∨ p = B)
    (hsegment : ∀ p ∈ Y, ∃ t : ℝ, L ≤ t ∧ t ≤ U ∧ p = t • v + o)
    (hAB : dist A B ≠ dist (L • v + o) (U • v + o)) :
    multiplicity X (dist (L • v + o) (U • v + o)) ≤ 5 := by
  classical
  apply multiplicity_le_five_of_core X Y A B _ s(L • v + o, U • v + o) hcover
  · intro x hx y hy _ hd
    exact segment_diameter_pair_unique o v L U hv hLU x y
      (hsegment x hx) (hsegment y hy) hd
  · apply line_sphere_card_le_two _ o v A _ hv
    · intro q hq
      obtain ⟨t, _, _, ht⟩ := hsegment q (Finset.mem_filter.mp hq).1
      exact ⟨t, ht⟩
    · intro q hq
      simpa only [dist_comm] using (Finset.mem_filter.mp hq).2
  · apply line_sphere_card_le_two _ o v B _ hv
    · intro q hq
      obtain ⟨t, _, _, ht⟩ := hsegment q (Finset.mem_filter.mp hq).1
      exact ⟨t, ht⟩
    · intro q hq
      simpa only [dist_comm] using (Finset.mem_filter.mp hq).2
  · exact hAB

/-- An injective rational physical map sends a finite nontrivial rational
coordinate line into the real segment between two actual extreme points. -/
theorem rational_line_segment
    (F : RationalRankThree.Q3 →ₗ[ℚ] Plane) (hF : Function.Injective F)
    (Y : Finset RationalRankThree.Q3) (hY : 2 ≤ Y.card)
    (hline : ∀ p ∈ Y, ∀ q ∈ Y, p 1 = q 1 ∧ p 2 = q 2) :
    ∃ C ∈ Y, ∃ D ∈ Y, ∃ v : Plane, ∃ U : ℝ,
      v ≠ 0 ∧ 0 < U ∧ F D = U • v + F C ∧
      ∀ p ∈ Y, ∃ t : ℝ, 0 ≤ t ∧ t ≤ U ∧ F p = t • v + F C := by
  classical
  have hne : Y.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨C, hC, hmin⟩ := Y.exists_min_image (fun p => p 0) hne
  obtain ⟨D, hD, hmax⟩ := Y.exists_max_image (fun p => p 0) hne
  have hcoord_inj : ∀ p ∈ Y, ∀ q ∈ Y, p 0 = q 0 → p = q := by
    intro p hp q hq he
    have htrans := hline p hp q hq
    ext i
    fin_cases i
    · exact he
    · exact htrans.1
    · exact htrans.2
  have hlt : C 0 < D 0 := by
    apply lt_of_le_of_ne (hmin D hD)
    intro he
    have hone : Y.card ≤ 1 := Finset.card_le_one.mpr (by
      intro p hp q hq
      apply hcoord_inj p hp q hq
      have hpmin := hmin p hp
      have hpmax := hmax p hp
      have hqmin := hmin q hq
      have hqmax := hmax q hq
      linarith)
    omega
  let e : RationalRankThree.Q3 := Pi.single 0 1
  have he : e ≠ 0 := by
    intro heq
    have he0 := congrFun heq 0
    norm_num [e] at he0
  have hrep : ∀ p ∈ Y, F p = ((p 0 : ℝ) - (C 0 : ℝ)) • F e + F C := by
    intro p hp
    have htrans := hline p hp C hC
    have hp : p = (p 0 - C 0) • e + C := by
      ext i
      fin_cases i <;> simp [e, htrans.1, htrans.2]
    calc
      F p = F ((p 0 - C 0) • e + C) := congrArg F hp
      _ = (p 0 - C 0) • F e + F C := by rw [map_add, map_smul]
      _ = ((p 0 : ℝ) - (C 0 : ℝ)) • F e + F C := by
        rw [← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_sub]
  refine ⟨C, hC, D, hD, F e, (D 0 : ℝ) - (C 0 : ℝ), ?_, ?_, hrep D hD, ?_⟩
  · intro hzero
    exact he (hF (hzero.trans F.map_zero.symm))
  · exact sub_pos.mpr (by exact_mod_cast hlt)
  · intro p hp
    refine ⟨(p 0 : ℝ) - (C 0 : ℝ), ?_, ?_, hrep p hp⟩
    · exact sub_nonneg.mpr (by exact_mod_cast hmin p hp)
    · exact sub_le_sub_right (by exact_mod_cast hmax p hp) _

private theorem coordinate_ne_of_antipodal
    (x y A B : RationalRankThree.Q3) (i : Fin 3) (hAB : A i ≠ B i)
    (h : x - y = A - B ∨ x - y = -(A - B)) : x i ≠ y i := by
  intro he
  rcases h with h | h
  · have hc := congrFun h i
    simp only [Pi.sub_apply, he, sub_self] at hc
    exact hAB (sub_eq_zero.mp hc.symm)
  · have hc := congrFun h i
    simp only [Pi.sub_apply, Pi.neg_apply, he, sub_self] at hc
    exact hAB (sub_eq_zero.mp (neg_eq_zero.mp hc.symm))

/-- In the explicit mixed configuration, the collision-free exceptional length
has exactly one original unordered pair. This uses the global exceptional-pair
coverage, not uniqueness of arbitrary diameter lengths. -/
theorem exceptional_multiplicity_eq_one
    (F : RationalRankThree.Q3 →ₗ[ℚ] Plane) (hF : Function.Injective F)
    (X : Finset RationalRankThree.Q3) (A B : RationalRankThree.Q3)
    (hA : A ∈ X) (hB : B ∈ X) (hAB1 : A 1 ≠ B 1) (hAB2 : A 2 ≠ B 2)
    (hunique : ∀ x ∈ X, ∀ y ∈ X, x 1 ≠ y 1 → x 2 ≠ y 2 →
      (x = A ∧ y = B) ∨ (x = B ∧ y = A))
    (hclass : ∀ x ∈ X, ∀ y ∈ X,
      dist (F x) (F y) = dist (F A) (F B) → x - y = A - B ∨ x - y = -(A - B)) :
    multiplicity (X.image F) (dist (F A) (F B)) = 1 := by
  classical
  have hAB : A ≠ B := fun h => hAB1 (congrFun h 1)
  have hpair : ((pairs (X.image F)).filter fun e => pairDist e = dist (F A) (F B)) =
      {s(F A, F B)} := by
    ext e
    induction e using Sym2.ind with
    | _ p q =>
      constructor
      · intro he
        obtain ⟨hpq, hd⟩ := Finset.mem_filter.mp he
        obtain ⟨hp, hq, _⟩ := (mk_mem_pairs _ p q).mp hpq
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hq
        have hc := hclass x hx y hy hd
        rcases hunique x hx y hy
          (coordinate_ne_of_antipodal x y A B 1 hAB1 hc)
          (coordinate_ne_of_antipodal x y A B 2 hAB2 hc) with h | h
        · rcases h with ⟨rfl, rfl⟩
          exact Finset.mem_singleton_self _
        · rcases h with ⟨rfl, rfl⟩
          exact Finset.mem_singleton.mpr Sym2.eq_swap
      · intro he
        have heq := Finset.mem_singleton.mp he
        rw [heq]
        exact Finset.mem_filter.mpr ⟨(mk_mem_pairs _ _ _).mpr
          ⟨Finset.mem_image.mpr ⟨A, hA, rfl⟩,
            Finset.mem_image.mpr ⟨B, hB, rfl⟩, hF.ne hAB⟩, rfl⟩
  change (((pairs (X.image F)).filter fun e => pairDist e = dist (F A) (F B))).card = 1
  rw [hpair, Finset.card_singleton]

private theorem multiplicity_pos (X : Finset Plane) (a b : Plane)
    (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b) : 1 ≤ multiplicity X (dist a b) := by
  classical
  exact Finset.one_le_card.mpr ⟨s(a,b), Finset.mem_filter.mpr
    ⟨(mk_mem_pairs X a b).mpr ⟨ha, hb, hab⟩, rfl⟩⟩

/-- The mixed-branch consumer: Explicit unique exceptional-pair coverage, its
collision-free length class, and its diameter property yield two positive,
distinct, occurring sparse distances on `X.image F`. The unproved pencil
classifier and standing-negation implications are not hidden in this theorem. -/
theorem twoSparseDistances_of_mixed
    (F : RationalRankThree.Q3 →ₗ[ℚ] Plane) (hF : Function.Injective F)
    (X : Finset RationalRankThree.Q3) (hX : 5 ≤ X.card)
    (A B : RationalRankThree.Q3) (hA : A ∈ X) (hB : B ∈ X)
    (hAB1 : A 1 ≠ B 1) (hAB2 : A 2 ≠ B 2)
    (hunique : ∀ x ∈ X, ∀ y ∈ X, x 1 ≠ y 1 → x 2 ≠ y 2 →
      (x = A ∧ y = B) ∨ (x = B ∧ y = A))
    (hclass : ∀ x ∈ X, ∀ y ∈ X,
      dist (F x) (F y) = dist (F A) (F B) → x - y = A - B ∨ x - y = -(A - B))
    (hdiam : ∀ x ∈ X, ∀ y ∈ X, dist (F x) (F y) ≤ dist (F A) (F B)) :
    RationalRankThree.TwoSparseDistances (X.image F) := by
  classical
  let Y := (X.erase A).erase B
  have hAB : A ≠ B := fun h => hAB1 (congrFun h 1)
  have hYmem : ∀ p, p ∈ Y ↔ p ∈ X ∧ p ≠ A ∧ p ≠ B := by
    intro p
    simp only [Y, Finset.mem_erase]
    tauto
  have hYcard : 2 ≤ Y.card := by
    have h1 := Finset.card_erase_add_one hA
    have h2 := Finset.card_erase_add_one
      (Finset.mem_erase.mpr ⟨hAB.symm, hB⟩ : B ∈ X.erase A)
    change 2 ≤ ((X.erase A).erase B).card
    omega
  have hline : ∀ p ∈ Y, ∀ q ∈ Y, p 1 = q 1 ∧ p 2 = q 2 := by
    rcases RationalRankThreeMixed.core_on_one_line hA hB hAB1 hAB2 hunique with hc | hc
    · intro p hp q hq
      obtain ⟨hpX, hpA, hpB⟩ := (hYmem p).mp hp
      obtain ⟨hqX, hqA, hqB⟩ := (hYmem q).mp hq
      have hp' := hc p hpX hpA hpB
      have hq' := hc q hqX hqA hqB
      exact ⟨hp'.1.trans hq'.1.symm, hp'.2.trans hq'.2.symm⟩
    · intro p hp q hq
      obtain ⟨hpX, hpA, hpB⟩ := (hYmem p).mp hp
      obtain ⟨hqX, hqA, hqB⟩ := (hYmem q).mp hq
      have hp' := hc p hpX hpA hpB
      have hq' := hc q hqX hqA hqB
      exact ⟨hp'.1.trans hq'.1.symm, hp'.2.trans hq'.2.symm⟩
  obtain ⟨C, hC, D, hD, v, U, hv, hU, hDrep, hsegment⟩ :=
    rational_line_segment F hF Y hYcard hline
  have hCzero : (0 : ℝ) • v + F C = F C := by simp
  have hne : F C ≠ F D := by
    intro he
    have hd : dist ((0 : ℝ) • v + F C) (U • v + F C) = 0 := by
      rw [hCzero, ← hDrep, he, dist_self]
    rw [dist_line, zero_sub, abs_neg, abs_of_pos hU] at hd
    exact (ne_of_gt (mul_pos hU (norm_pos_iff.mpr hv))) hd
  have hstrict : dist (F C) (F D) < dist (F A) (F B) :=
    RationalRankThreeMixed.core_dist_lt_exceptional F hA hB
      ((hYmem C).mp hC).1 ((hYmem D).mp hD).1 hAB1
      (hline C hC D hD).1 hclass hdiam
  have hcover : ∀ p ∈ X.image F, p ∈ Y.image F ∨ p = F A ∨ p = F B := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    by_cases hqA : q = A
    · exact Or.inr (Or.inl (congrArg F hqA))
    by_cases hqB : q = B
    · exact Or.inr (Or.inr (congrArg F hqB))
    exact Or.inl (Finset.mem_image.mpr ⟨q, (hYmem q).mpr ⟨hq, hqA, hqB⟩, rfl⟩)
  have hsmall : multiplicity (X.image F) (dist (F C) (F D)) ≤ 5 := by
    have hc := segment_core_multiplicity_le_five (X.image F) (Y.image F)
      (F A) (F B) (F C) v 0 U hv hU hcover
      (by
        intro p hp
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
        exact hsegment q hq)
      (by simpa only [hCzero, ← hDrep] using ne_of_gt hstrict)
    simpa only [hCzero, ← hDrep] using hc
  have hlarge := exceptional_multiplicity_eq_one F hF X A B hA hB hAB1 hAB2 hunique hclass
  have hcard : (X.image F).card = X.card := Finset.card_image_of_injective X hF
  refine ⟨dist (F C) (F D), dist (F A) (F B), dist_pos.mpr hne,
    dist_pos.mpr (hF.ne hAB), ne_of_lt hstrict, ?_, ?_, ?_, ?_⟩
  · exact multiplicity_pos (X.image F) (F C) (F D)
      (Finset.mem_image.mpr ⟨C, ((hYmem C).mp hC).1, rfl⟩)
      (Finset.mem_image.mpr ⟨D, ((hYmem D).mp hD).1, rfl⟩) hne
  · omega
  · omega
  · omega

private theorem dist_sq_plane (p q : Plane) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
  simp [Fin.sum_univ_two, Real.dist_eq]

example : ∃ (F : RationalRankThree.Q3 →ₗ[ℚ] Plane)
    (X : Finset RationalRankThree.Q3) (A B : RationalRankThree.Q3),
    Function.Injective F ∧ 5 ≤ X.card ∧ A ∈ X ∧ B ∈ X ∧
    A 1 ≠ B 1 ∧ A 2 ≠ B 2 ∧
    (∀ x ∈ X, ∀ y ∈ X, x 1 ≠ y 1 → x 2 ≠ y 2 →
      (x = A ∧ y = B) ∨ (x = B ∧ y = A)) ∧
    (∀ x ∈ X, ∀ y ∈ X,
      dist (F x) (F y) = dist (F A) (F B) → x - y = A - B ∨ x - y = -(A - B)) ∧
    (∀ x ∈ X, ∀ y ∈ X, dist (F x) (F y) ≤ dist (F A) (F B)) ∧
    RationalRankThree.TwoSparseDistances (X.image F) := by
  classical
  let F : RationalRankThree.Q3 →ₗ[ℚ] Plane :=
    { toFun := fun u => WithLp.toLp 2 ![(u 0 : ℝ) + (u 2 : ℝ) * Real.sqrt 2, (u 1 : ℝ)]
      map_add' := by
        intro u v
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := by
        intro a u
        ext i
        fin_cases i <;> simp [Rat.smul_def] <;> ring }
  have hF : Function.Injective F := by
    intro u v he
    have he0 := congrArg (fun p : Plane => p 0) he
    have he1 := congrArg (fun p : Plane => p 1) he
    change (u 0 : ℝ) + (u 2 : ℝ) * Real.sqrt 2 =
      (v 0 : ℝ) + (v 2 : ℝ) * Real.sqrt 2 at he0
    change (u 1 : ℝ) = (v 1 : ℝ) at he1
    have h2 : u 2 = v 2 := by
      by_contra hn
      have hi := irrational_sqrt_two.ratCast_mul (sub_ne_zero.mpr hn)
      apply hi.ne_rat (v 0 - u 0)
      push_cast
      linarith
    have h0 : u 0 = v 0 := by
      rw [h2] at he0
      exact_mod_cast (by linarith : (u 0 : ℝ) = (v 0 : ℝ))
    ext i
    fin_cases i
    · exact h0
    · exact_mod_cast he1
    · exact h2
  let A : RationalRankThree.Q3 := ![0, 0, 0]
  let B : RationalRankThree.Q3 := ![0, 3, 1]
  let C : RationalRankThree.Q3 := ![-1, 0, 1]
  let D : RationalRankThree.Q3 := ![0, 0, 1]
  let E : RationalRankThree.Q3 := ![1, 0, 1]
  let X : Finset RationalRankThree.Q3 := {A, B, C, D, E}
  have hX : 5 ≤ X.card := by decide
  have hA : A ∈ X := by simp [X]
  have hB : B ∈ X := by simp [X]
  have hAB1 : A 1 ≠ B 1 := by norm_num [A, B]
  have hAB2 : A 2 ≠ B 2 := by norm_num [A, B, Matrix.cons_val_two]
  have hunique : ∀ x ∈ X, ∀ y ∈ X, x 1 ≠ y 1 → x 2 ≠ y 2 →
      (x = A ∧ y = B) ∨ (x = B ∧ y = A) := by decide
  have hsqrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hsqrt2 : Real.sqrt 2 < 2 := by nlinarith
  have hstrict : ∀ x ∈ X, ∀ y ∈ X,
      (x = A ∧ y = B) ∨ (x = B ∧ y = A) ∨
      dist (F x) (F y) < dist (F A) (F B) := by
    intro x hx y hy
    simp only [X, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact Or.inl ⟨rfl, rfl⟩
      | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      | apply Or.inr; apply Or.inr
        apply (sq_lt_sq₀ (dist_nonneg) (dist_nonneg)).mp
        rw [dist_sq_plane, dist_sq_plane]
        norm_num [F, A, B, C, D, E, Matrix.cons_val_two] <;> nlinarith
  have hclass : ∀ x ∈ X, ∀ y ∈ X,
      dist (F x) (F y) = dist (F A) (F B) →
      x - y = A - B ∨ x - y = -(A - B) := by
    intro x hx y hy hd
    rcases hstrict x hx y hy with h | h | h
    · rcases h with ⟨rfl, rfl⟩
      exact Or.inl rfl
    · rcases h with ⟨rfl, rfl⟩
      exact Or.inr (by module)
    · exact False.elim ((ne_of_lt h) hd)
  have hdiam : ∀ x ∈ X, ∀ y ∈ X, dist (F x) (F y) ≤ dist (F A) (F B) := by
    intro x hx y hy
    rcases hstrict x hx y hy with h | h | h
    · rcases h with ⟨rfl, rfl⟩
      exact le_rfl
    · rcases h with ⟨rfl, rfl⟩
      exact le_of_eq (dist_comm _ _)
    · exact h.le
  exact ⟨F, X, A, B, hF, hX, hA, hB, hAB1, hAB2, hunique, hclass, hdiam,
    twoSparseDistances_of_mixed F hF X hX A B hA hB hAB1 hAB2 hunique hclass hdiam⟩

end Erdos132.RationalRankThreeMixedCounting
