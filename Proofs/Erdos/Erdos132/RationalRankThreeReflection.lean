module

public import Erdos.Erdos132.TwoInteriorCircle

@[expose] public section

set_option autoImplicit false

open Erdos132.TwoInteriorCircle

namespace Erdos132.RationalRankThreeReflection

/-- In a strip narrower than twice a nonzero horizontal step, points with fixed absolute
coordinate offsets from one center occupy at most two positions. The zero horizontal
step is allowed as well. -/
theorem offset_card_le_two (S : Finset Plane) (p : Plane) (a b L U : ℝ)
    (hstrip : ∀ q ∈ S, L ≤ q 0 ∧ q 0 ≤ U)
    (hoff : ∀ q ∈ S, |q 0 - p 0| = a ∧ |q 1 - p 1| = b)
    (hwide : a = 0 ∨ U - L < 2 * a) : S.card ≤ 2 := by
  classical
  have hx : ∀ q ∈ S, ∀ r ∈ S, q 0 = r 0 := by
    intro q hq r hr
    have hqoff := (hoff q hq).1
    have hroff := (hoff r hr).1
    rcases hwide with ha | ha
    · rw [ha, abs_eq_zero] at hqoff hroff
      linarith
    · have hqs := hstrip q hq
      have hrs := hstrip r hr
      rcases (abs_eq (by linarith [abs_nonneg (q 0 - p 0)] : 0 ≤ a)).mp hqoff with hq' | hq' <;>
        rcases (abs_eq (by linarith [abs_nonneg (r 0 - p 0)] : 0 ≤ a)).mp hroff with hr' | hr' <;>
        linarith
  have hmap : Set.MapsTo (fun q : Plane => q 1) S ({p 1 + b, p 1 - b} : Finset ℝ) := by
    intro q hq
    have hqoff := (hoff q hq).2
    have hb : 0 ≤ b := hqoff ▸ abs_nonneg _
    rcases (abs_eq hb).mp hqoff with h | h
    · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      exact Or.inl (by linarith)
    · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      exact Or.inr (by linarith)
  have hinj : Set.InjOn (fun q : Plane => q 1) S := by
    intro q hq r hr he
    ext i
    fin_cases i
    · exact hx q hq r hr
    · exact he
  exact (Finset.card_le_card_of_injOn _ hmap hinj).trans Finset.card_le_two

/-- If every point has at most two neighbors at a distance, that distance has at most
one unordered pair per point, by counting endpoint incidences. -/
theorem multiplicity_le_card_of_degree_two (X : Finset Plane) (d : ℝ)
    (hdegree : ∀ p ∈ X, (X.filter fun q => q ≠ p ∧ dist q p = d).card ≤ 2) :
    multiplicity X d ≤ X.card := by
  classical
  let Q := (pairs X).filter fun e => pairDist e = d
  have hm : ∀ e ∈ Q, 2 ≤ (X.bipartiteAbove (fun e p => p ∈ e) e).card := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hp := (mk_mem_pairs X a b).mp (Finset.mem_filter.mp he).1
      have hfilter : X.bipartiteAbove (fun e p => p ∈ e) s(a,b) = {a,b} := by
        ext p
        simp only [Finset.bipartiteAbove, Finset.mem_filter, Finset.mem_insert,
          Finset.mem_singleton, Sym2.mem_iff]
        aesop
      rw [hfilter, Finset.card_pair hp.2.2]
  have hn : ∀ p ∈ X, (Q.bipartiteBelow (fun e p => p ∈ e) p).card ≤ 2 := by
    intro p hp
    have hsub : Q.bipartiteBelow (fun e p => p ∈ e) p ⊆
        (X.filter fun q => q ≠ p ∧ dist q p = d).image (fun q => s(p,q)) := by
      intro e he
      have hq := Finset.mem_filter.mp he
      have he' := Finset.mem_filter.mp hq.1
      induction e using Sym2.ind with
      | _ a b =>
        have hab := (mk_mem_pairs X a b).mp he'.1
        have hd : dist a b = d := he'.2
        have hem : p = a ∨ p = b := by simpa using hq.2
        rcases hem with rfl | rfl
        · exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr
            ⟨hab.2.1, hab.2.2.symm, by simpa only [dist_comm] using hd⟩, rfl⟩
        · exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr
            ⟨hab.1, hab.2.2, hd⟩, Sym2.eq_swap⟩
    have hc := Finset.card_le_card hsub
    exact hc.trans (Finset.card_image_le.trans (hdegree p hp))
  have hc : Q.card • (2 : ℕ) ≤ X.card • (2 : ℕ) :=
    Finset.card_nsmul_le_card_nsmul (fun (e : Sym2 Plane) (p : Plane) => p ∈ e) hm hn
  change Q.card ≤ X.card
  exact (Nat.mul_le_mul_right_iff (by decide : 0 < 2)).mp hc

/-- Under fixed-frame reflection, a class with zero horizontal component, or a
horizontal component exceeding half the strip width, has at most `X.card` pairs. -/
theorem width_class_bound (X : Finset Plane)
    (hreflection : ∀ p ∈ X, ∀ q ∈ X, ∀ r ∈ X, ∀ s ∈ X,
      dist p q = dist r s → ∀ i : Fin 2, |p i - q i| = |r i - s i|)
    (L U : ℝ) (hstrip : ∀ p ∈ X, L ≤ p 0 ∧ p 0 ≤ U)
    (u v : Plane) (hu : u ∈ X) (hv : v ∈ X)
    (hwide : u 0 = v 0 ∨ U - L < 2 * |u 0 - v 0|) :
    multiplicity X (dist u v) ≤ X.card := by
  classical
  apply multiplicity_le_card_of_degree_two
  intro p hp
  apply offset_card_le_two _ p |u 0 - v 0| |u 1 - v 1| L U
  · intro q hq
    exact hstrip q (Finset.mem_filter.mp hq).1
  · intro q hq
    have hmem := Finset.mem_filter.mp hq
    have he := hreflection q hmem.1 p hp u hu v hv hmem.2.2
    exact ⟨he 0, he 1⟩
  · rcases hwide with h | h
    · exact Or.inl (by rw [h, sub_self, abs_zero])
    · exact Or.inr h

/-- A genuine pair contributes a positive distance with positive true multiplicity. -/
theorem pair_occurs (X : Finset Plane) (u v : Plane) (hu : u ∈ X) (hv : v ∈ X)
    (hne : u ≠ v) : 0 < dist u v ∧ 1 ≤ multiplicity X (dist u v) := by
  classical
  refine ⟨dist_pos.mpr hne, ?_⟩
  apply Finset.one_le_card.mpr
  exact ⟨s(u,v), Finset.mem_filter.mpr ⟨(mk_mem_pairs X u v).mpr ⟨hu,hv,hne⟩, rfl⟩⟩

/-- On a vertical line, Euclidean distance is the absolute difference of ordinates. -/
theorem dist_eq_abs_vertical (u v : Plane) (hx : u 0 = v 0) :
    dist u v = |u 1 - v 1| := by
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, hx, Real.sqrt_sq_eq_abs]

/-- Four points in a positive-width strip whose boundaries are attained contain a
second genuine pair with smaller horizontal gap, either zero or greater than half
that width. -/
theorem second_width_pair (X : Finset Plane) (hcard : 4 ≤ X.card)
    (L U : ℝ) (hLU : L < U)
    (hstrip : ∀ p ∈ X, L ≤ p 0 ∧ p 0 ≤ U)
    (p q : Plane) (hp : p ∈ X) (hq : q ∈ X) (hpL : p 0 = L) (hqU : q 0 = U) :
    ∃ u ∈ X, ∃ v ∈ X, u ≠ v ∧ |u 0 - v 0| < U - L ∧
      (u 0 = v 0 ∨ U - L < 2 * |u 0 - v 0|) := by
  classical
  by_cases hvertical : ∃ u ∈ X, ∃ v ∈ X, u ≠ v ∧ u 0 = v 0
  · obtain ⟨u,hu,v,hv,hne,hx⟩ := hvertical
    refine ⟨u,hu,v,hv,hne,?_,Or.inl hx⟩
    rw [hx,sub_self,abs_zero]
    linarith
  have hinj : Set.InjOn (fun u : Plane => u 0) X := by
    intro u hu v hv he
    by_contra hne
    exact hvertical ⟨u,hu,v,hv,hne,he⟩
  have hinterior : ∃ s ∈ X, L < s 0 ∧ s 0 < U ∧ 2 * s 0 ≠ L + U := by
    by_contra! hn
    have hmap : Set.MapsTo (fun s : Plane => s 0) X
        ({L,U,(L+U)/2} : Finset ℝ) := by
      intro s hs
      have hb := hstrip s hs
      have hm := hn s hs
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      by_cases hl : s 0 = L
      · exact Or.inl hl
      by_cases hu : s 0 = U
      · exact Or.inr (Or.inl hu)
      have hLs : L < s 0 := lt_of_le_of_ne hb.1 (Ne.symm hl)
      have hsU : s 0 < U := lt_of_le_of_ne hb.2 hu
      exact Or.inr (Or.inr (by have he := hm hLs hsU; linarith))
    have hc := (Finset.card_le_card_of_injOn _ hmap hinj).trans Finset.card_le_three
    omega
  obtain ⟨s,hs,hLs,hsU,hmid⟩ := hinterior
  by_cases hleft : 2 * s 0 < L + U
  · refine ⟨s,hs,q,hq,?_,?_,Or.inr ?_⟩
    · intro he
      rw [he,hqU] at hsU
      exact (lt_irrefl U) hsU
    · rw [hqU, abs_of_neg (by linarith : s 0 - U < 0)]
      linarith
    · rw [hqU, abs_of_neg (by linarith : s 0 - U < 0)]
      linarith
  · refine ⟨s,hs,p,hp,?_,?_,Or.inr ?_⟩
    · intro he
      rw [he,hpL] at hLs
      exact (lt_irrefl L) hLs
    · rw [hpL, abs_of_pos (by linarith : 0 < s 0 - L)]
      linarith
    · rw [hpL, abs_of_pos (by linarith : 0 < s 0 - L)]
      rcases lt_or_gt_of_ne hmid with h | h <;> linarith

/-- The fixed-frame reflection theorem: Every finite planar configuration of at least
four points whose equal-length pairs have equal absolute coordinate components has
two distinct occurring positive distances, each represented by at most `X.card`
unordered pairs. No rank or collision reduction is assumed. -/
theorem two_sparse_distances (X : Finset Plane) (hcard : 4 ≤ X.card)
    (hreflection : ∀ p ∈ X, ∀ q ∈ X, ∀ r ∈ X, ∀ s ∈ X,
      dist p q = dist r s → ∀ i : Fin 2, |p i - q i| = |r i - s i|) :
    ∃ d e : ℝ, 0 < d ∧ 0 < e ∧ d ≠ e ∧
      1 ≤ multiplicity X d ∧ multiplicity X d ≤ X.card ∧
      1 ≤ multiplicity X e ∧ multiplicity X e ≤ X.card := by
  classical
  have hnon : X.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p,hp,hmin⟩ := X.exists_min_image (fun u : Plane => u 0) hnon
  obtain ⟨q,hq,hmax⟩ := X.exists_max_image (fun u : Plane => u 0) hnon
  have hstrip : ∀ u ∈ X, p 0 ≤ u 0 ∧ u 0 ≤ q 0 :=
    fun u hu => ⟨hmin u hu,hmax u hu⟩
  by_cases hzero : p 0 = q 0
  · have hx : ∀ u ∈ X, ∀ v ∈ X, u 0 = v 0 := by
      intro u hu v hv
      have hbu := hstrip u hu
      have hbv := hstrip v hv
      linarith
    obtain ⟨r,hr,hminY⟩ := X.exists_min_image (fun u : Plane => u 1) hnon
    obtain ⟨s,hs,hmaxY⟩ := X.exists_max_image (fun u : Plane => u 1) hnon
    obtain ⟨t,ht,hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({r,s} : Finset Plane).card < X.card from lt_of_le_of_lt Finset.card_le_two (by omega))
    have hnot' : t ≠ r ∧ t ≠ s := by
      simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using hnot
    have htr : t ≠ r := hnot'.1
    have hts : t ≠ s := hnot'.2
    have hry : r 1 < t 1 := by
      by_contra hn
      have he : t 1 = r 1 := le_antisymm (le_of_not_gt hn) (hminY t ht)
      apply htr
      ext i
      fin_cases i
      · exact hx t ht r hr
      · exact he
    have hsy : t 1 < s 1 := by
      by_contra hn
      have he : t 1 = s 1 := le_antisymm (hmaxY t ht) (le_of_not_gt hn)
      apply hts
      ext i
      fin_cases i
      · exact hx t ht s hs
      · exact he
    have hrt : r ≠ t := htr.symm
    have hrs : r ≠ s := by intro he; rw [he] at hry; linarith
    have hocc1 := pair_occurs X r t hr ht hrt
    have hocc2 := pair_occurs X r s hr hs hrs
    refine ⟨dist r t,dist r s,hocc1.1,hocc2.1,?_,hocc1.2,?_,hocc2.2,?_⟩
    · rw [dist_eq_abs_vertical r t (hx r hr t ht),
        dist_eq_abs_vertical r s (hx r hr s hs),
        abs_of_neg (by linarith : r 1 - t 1 < 0),
        abs_of_neg (by linarith : r 1 - s 1 < 0)]
      linarith
    · exact width_class_bound X hreflection _ _ hstrip r t hr ht (Or.inl (hx r hr t ht))
    · exact width_class_bound X hreflection _ _ hstrip r s hr hs (Or.inl (hx r hr s hs))
  · have hpos : p 0 < q 0 := lt_of_le_of_ne (hmin q hq) hzero
    obtain ⟨u,hu,v,hv,huv,hgap,hwide⟩ :=
      second_width_pair X hcard (p 0) (q 0) hpos hstrip p q hp hq rfl rfl
    have hpq : p ≠ q := by intro he; exact hzero (congrArg (fun z : Plane => z 0) he)
    have hocc1 := pair_occurs X p q hp hq hpq
    have hocc2 := pair_occurs X u v hu hv huv
    refine ⟨dist p q,dist u v,hocc1.1,hocc2.1,?_,hocc1.2,?_,hocc2.2,?_⟩
    · intro he
      have hcomp := hreflection p hp q hq u hu v hv he 0
      rw [abs_of_neg (by linarith : p 0 - q 0 < 0)] at hcomp
      linarith
    · apply width_class_bound X hreflection _ _ hstrip p q hp hq
      right
      rw [abs_of_neg (by linarith : p 0 - q 0 < 0)]
      linarith
    · exact width_class_bound X hreflection _ _ hstrip u v hu hv hwide

/-- Joint satisfiability of the full reflection theorem on a genuinely two-dimensional
four-point rectangle with side lengths two and one. Equal Euclidean lengths in this
rectangle have equal absolute coordinate components. -/
theorem rectangle_fixture : ∃ X : Finset Plane, 4 ≤ X.card ∧
    (∀ p ∈ X, ∀ q ∈ X, ∀ r ∈ X, ∀ s ∈ X,
      dist p q = dist r s → ∀ i : Fin 2, |p i - q i| = |r i - s i|) ∧
    ∃ p ∈ X, ∃ q ∈ X, ∃ r ∈ X,
      p 0 ≠ q 0 ∧ p 1 ≠ r 1 := by
  classical
  let A : Plane := WithLp.toLp 2 ![0,0]
  let B : Plane := WithLp.toLp 2 ![2,0]
  let C : Plane := WithLp.toLp 2 ![0,1]
  let D : Plane := WithLp.toLp 2 ![2,1]
  let X : Finset Plane := {A,B,C,D}
  refine ⟨X,?_,?_,?_⟩
  · norm_num [X,A,B,C,D,Finset.card_insert_of_notMem,WithLp.ext_iff,
      funext_iff,Fin.forall_fin_two]
  · have hx : ∀ p ∈ X, ∀ q ∈ X, |p 0 - q 0| = 0 ∨ |p 0 - q 0| = 2 := by
      intro p hp q hq
      simp only [X,Finset.mem_insert,Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl | rfl <;>
        rcases hq with rfl | rfl | rfl | rfl <;> norm_num [A,B,C,D]
    have hy : ∀ p ∈ X, ∀ q ∈ X, |p 1 - q 1| = 0 ∨ |p 1 - q 1| = 1 := by
      intro p hp q hq
      simp only [X,Finset.mem_insert,Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl | rfl <;>
        rcases hq with rfl | rfl | rfl | rfl <;> norm_num [A,B,C,D]
    intro p hp q hq r hr s hs he i
    have he2 := congrArg (fun d : ℝ => d ^ 2) he
    simp only [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two,Real.dist_eq] at he2
    rcases hx p hp q hq with hx1 | hx1 <;>
      rcases hx r hr s hs with hx2 | hx2 <;>
      rcases hy p hp q hq with hy1 | hy1 <;>
      rcases hy r hr s hs with hy2 | hy2 <;>
      norm_num [hx1,hx2,hy1,hy2] at he2 <;>
      fin_cases i <;> simp [hx1,hx2,hy1,hy2]
  · refine ⟨A,by simp [X],B,by simp [X],C,by simp [X],?_,?_⟩ <;>
      norm_num [A,B,C]

example : ∃ (S : Finset Plane) (p : Plane), S.card = 2 ∧
    (∀ q ∈ S, (0 : ℝ) ≤ q 0 ∧ q 0 ≤ 0) ∧
    (∀ q ∈ S, |q 0 - p 0| = 0 ∧ |q 1 - p 1| = 1) ∧
    ((0 : ℝ) = 0 ∨ 0 - 0 < 2 * 0) := by
  classical
  let A : Plane := WithLp.toLp 2 ![0,0]
  let B : Plane := WithLp.toLp 2 ![0,2]
  let p : Plane := WithLp.toLp 2 ![0,1]
  refine ⟨{A,B},p,?_,?_,?_,Or.inl rfl⟩
  · norm_num [A,B,WithLp.ext_iff,funext_iff,Fin.forall_fin_two]
  · intro q hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> norm_num [A,B]
  · intro q hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> norm_num [A,B,p]

end Erdos132.RationalRankThreeReflection
