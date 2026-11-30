module

public import Erdos.Erdos132.RationalRankThreeDiagonal
public import Erdos.Erdos132.RationalRankThreeNegation

public section

set_option autoImplicit false

open Erdos132.TwoInteriorCircle

namespace Erdos132.RationalRankThreeDiagonal

/-- A triangle-free finite graph that becomes a matching after deleting a distinguished
vertex has strictly fewer edges than vertices. Edges are the canonical unordered pairs. -/
theorem card_lt_of_triangle_free_matching_delete
    {α : Type*} (V : Finset α) (E : Finset (Sym2 α)) (z : α) (hz : z ∈ V)
    (hends : ∀ a b, s(a, b) ∈ E → a ∈ V ∧ b ∈ V ∧ a ≠ b)
    (htriangle : ∀ a b c, s(a, b) ∈ E → s(b, c) ∈ E → s(a, c) ∈ E → False)
    (hmatching : ∀ a b c, a ≠ z → b ≠ z → c ≠ z →
      s(a, b) ∈ E → s(a, c) ∈ E → b = c) :
    E.card < V.card := by
  classical
  have hex : ∀ e ∈ E, ∃ v, v ∈ V.erase z ∧
      ∃ u, e = s(u, v) ∧ (u = z ∨ s(z, v) ∉ E) := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨ha, hb, hab⟩ := hends a b he
      by_cases haz : a = z
      · exact ⟨b, Finset.mem_erase.mpr ⟨by simpa [haz] using hab.symm, hb⟩,
          a, rfl, Or.inl haz⟩
      by_cases hbz : b = z
      · exact ⟨a, Finset.mem_erase.mpr ⟨haz, ha⟩,
          b, Sym2.eq_swap, Or.inl hbz⟩
      by_cases hza : s(z, a) ∈ E
      · have hzb : s(z, b) ∉ E := fun h => htriangle z a b hza he h
        exact ⟨b, Finset.mem_erase.mpr ⟨hbz, hb⟩, a, rfl, Or.inr hzb⟩
      · exact ⟨a, Finset.mem_erase.mpr ⟨haz, ha⟩,
          b, Sym2.eq_swap, Or.inr hza⟩
  choose f hf using fun e : {e // e ∈ E} => hex e.val e.property
  let g : {e // e ∈ E} → {v // v ∈ V.erase z} := fun e => ⟨f e, (hf e).1⟩
  have hg : Function.Injective g := by
    intro e e' hgg
    have hv : f e = f e' := congrArg Subtype.val hgg
    obtain ⟨u, heu, hu⟩ := (hf e).2
    obtain ⟨u', heu', hu'⟩ := (hf e').2
    have he : s(u, f e) ∈ E := heu ▸ e.property
    have he'0 : s(u', f e') ∈ E := heu' ▸ e'.property
    have he' : s(u', f e) ∈ E := by simpa only [← hv] using he'0
    have hvz : f e ≠ z := (Finset.mem_erase.mp (hf e).1).1
    have huu : u = u' := by
      by_cases huz : u = z
      · rcases hu' with hu'z | hu'not
        · exact huz.trans hu'z.symm
        · exact False.elim (hu'not (by simpa only [← hv, huz] using he))
      by_cases hu'z : u' = z
      · rcases hu with huz' | hunot
        · exact False.elim (huz huz')
        · exact False.elim (hunot (by simpa only [hu'z] using he'))
      exact hmatching (f e) u u' hvz huz hu'z
        (by simpa only [Sym2.eq_swap] using he)
        (by simpa only [Sym2.eq_swap] using he')
    apply Subtype.ext
    exact heu.trans ((congrArg (fun t => s(t, f e)) huu).trans (by
      simpa only [← hv] using heu'.symm))
  have hcard : E.card ≤ (V.erase z).card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g hg
  exact hcard.trans_lt (Finset.card_erase_lt_of_mem hz)

example : (∅ : Finset (Sym2 (Fin 1))).card < ({0} : Finset (Fin 1)).card := by
  apply card_lt_of_triangle_free_matching_delete _ _ 0 (by simp)
  · intro a b h; simp at h
  · intro a b c h; simp at h
  · intro a b c ha; exact False.elim (ha (Subsingleton.elim a 0))

/-- A nonempty coordinate fibre has fewer selected-product edges than points when a
comparison point lies outside it and all full-support pairs globally coincide. -/
theorem coordinate_fibre_card_lt
    (X : Finset (Fin 3 → ℚ)) (i j k : Fin 3)
    (hcover : ∀ l, l = i ∨ l = j ∨ l = k)
    (hglobal : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, ∀ d ∈ X,
      (∀ l, (a - b) l ≠ 0) → (∀ l, (c - d) l ≠ 0) → s(a, b) = s(c, d))
    (t : ℚ) (w : Fin 3 → ℚ) (hw : w ∈ X) (hwk : w k ≠ t)
    (hV : (X.filter (fun p => p k = t)).Nonempty)
    (E : Finset (Sym2 (Fin 3 → ℚ))) (K : ℚ) (hK : K ≠ 0)
    (hends : ∀ a b, s(a, b) ∈ E →
      a ∈ X ∧ b ∈ X ∧ a ≠ b ∧ a k = t ∧ b k = t)
    (hprod : ∀ a b, s(a, b) ∈ E → (a - b) i * (a - b) j = K) :
    E.card < (X.filter (fun p => p k = t)).card := by
  classical
  let V := X.filter (fun p => p k = t)
  have hex : ∃ z ∈ V, ∀ p ∈ V, p ≠ z → p i = w i ∨ p j = w j := by
    by_cases hbad : ∃ z ∈ V, z i ≠ w i ∧ z j ≠ w j
    · obtain ⟨z, hz, hzi, hzj⟩ := hbad
      refine ⟨z, hz, ?_⟩
      intro p hp hpz
      by_contra hpcross
      push Not at hpcross
      have hzX := (Finset.mem_filter.mp hz).1
      have hpX := (Finset.mem_filter.mp hp).1
      have hzk : z k ≠ w k := by
        rw [(Finset.mem_filter.mp hz).2]
        exact hwk.symm
      have hpk : p k ≠ w k := by
        rw [(Finset.mem_filter.mp hp).2]
        exact hwk.symm
      exact hpz (fibre_cross_exception_unique X i j k hcover hglobal w p z hw hpX hzX
        hpk hzk hpcross.1 hpcross.2 hzi hzj)
    · obtain ⟨z, hz⟩ := hV
      refine ⟨z, hz, ?_⟩
      intro p hp hpz
      by_contra hpcross
      push Not at hpcross
      exact hbad ⟨p, hp, hpcross⟩
  obtain ⟨z, hz, hcross⟩ := hex
  apply card_lt_of_triangle_free_matching_delete V E z hz
  · intro a b he
    obtain ⟨ha, hb, hab, hak, hbk⟩ := hends a b he
    exact ⟨Finset.mem_filter.mpr ⟨ha, hak⟩, Finset.mem_filter.mpr ⟨hb, hbk⟩, hab⟩
  · intro a b c hab hbc hac
    exact no_triangle_of_nonzero_product a b c i j K hK
      (hprod a b hab) (hprod b c hbc) (hprod a c hac)
  · intro a b c haz hbz hcz hab hac
    obtain ⟨ha, hb, hab', hak, hbk⟩ := hends a b hab
    obtain ⟨_, hc, _, _, hck⟩ := hends a c hac
    exact cross_partner_unique i j k hcover w a b c K hK
      (hcross a (Finset.mem_filter.mpr ⟨ha, hak⟩) haz)
      (hcross b (Finset.mem_filter.mpr ⟨hb, hbk⟩) hbz)
      (hcross c (Finset.mem_filter.mpr ⟨hc, hck⟩) hcz)
      (hbk.trans hck.symm) (hprod a b hab) (hprod a c hac)

/-- Injective coordinate realization preserves the canonical unordered-pair count of
each original Euclidean distance. No auxiliary notion of multiplicity is introduced. -/
theorem multiplicity_image_eq_card_filter
    (B : (Fin 3 → ℚ) →ₗ[ℚ] Plane) (hB : Function.Injective B)
    (X : Finset (Fin 3 → ℚ)) (d : ℝ) :
    multiplicity (X.image B) d =
      ((pairs X).filter (fun e => pairDist (Sym2.map B e) = d)).card := by
  classical
  have hinj : Function.Injective (Sym2.map B) := by
    intro e f hef
    induction e using Sym2.ind with
    | _ a b =>
      induction f using Sym2.ind with
      | _ c d =>
        change s(B a, B b) = s(B c, B d) at hef
        rcases Sym2.eq_iff.mp hef with he | he
        · exact Sym2.eq_iff.mpr (Or.inl ⟨hB he.1, hB he.2⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨hB he.1, hB he.2⟩)
  have himage : (((pairs X).filter (fun e => pairDist (Sym2.map B e) = d)).image
      (Sym2.map B)) = (pairs (X.image B)).filter (fun e => pairDist e = d) := by
    ext e
    constructor
    · intro he
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hf, hdist⟩ := Finset.mem_filter.mp hf
      refine Finset.mem_filter.mpr ⟨?_, hdist⟩
      induction f using Sym2.ind with
      | _ a b =>
        obtain ⟨ha, hb, hab⟩ := (mk_mem_pairs X a b).mp hf
        exact (mk_mem_pairs _ _ _).mpr ⟨Finset.mem_image.mpr ⟨a, ha, rfl⟩,
          Finset.mem_image.mpr ⟨b, hb, rfl⟩, fun h => hab (hB h)⟩
    · intro he
      obtain ⟨he, hdist⟩ := Finset.mem_filter.mp he
      induction e using Sym2.ind with
      | _ a b =>
        obtain ⟨ha, hb, hab⟩ := (mk_mem_pairs _ a b).mp he
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hb
        exact Finset.mem_image.mpr ⟨s(c, f), Finset.mem_filter.mpr
          ⟨(mk_mem_pairs _ _ _).mpr ⟨hc, hf, fun h => hab (congrArg B h)⟩, hdist⟩, rfl⟩
  rw [Erdos132.TwoInteriorCircle.multiplicity, ← himage, Finset.card_image_of_injective _ hinj]

/-- Fixed nonzero-product edges have fewer edges than points when each coordinate
fibre has an outside point. The fibre graph bounds are summed, not assumed. -/
theorem coordinate_edges_card_lt
    (X : Finset (Fin 3 → ℚ)) (hX : X.Nonempty) (i j k : Fin 3)
    (hcover : ∀ l, l = i ∨ l = j ∨ l = k)
    (hglobal : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, ∀ d ∈ X,
      (∀ l, (a - b) l ≠ 0) → (∀ l, (c - d) l ≠ 0) → s(a, b) = s(c, d))
    (houtside : ∀ t ∈ X.image (fun p => p k), ∃ w ∈ X, w k ≠ t)
    (E : Finset (Sym2 (Fin 3 → ℚ))) (K : ℚ) (hK : K ≠ 0)
    (hends : ∀ a b, s(a, b) ∈ E → a ∈ X ∧ b ∈ X ∧ a ≠ b ∧ a k = b k)
    (hprod : ∀ a b, s(a, b) ∈ E → (a - b) i * (a - b) j = K) :
    E.card < X.card := by
  classical
  let f : Sym2 (Fin 3 → ℚ) → ℚ :=
    Sym2.lift ⟨fun a b => (a k + b k) / 2, fun a b => by dsimp only; rw [add_comm]⟩
  have hf : ∀ a b, a k = b k → f s(a, b) = a k := by
    intro a b hab
    change (a k + b k) / 2 = a k
    rw [hab]
    ring
  have hmap : (E : Set _).MapsTo f (X.image (fun p => p k)) := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨ha, _, _, hab⟩ := hends a b he
      rw [hf a b hab]
      exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
  have hsum : ∀ t ∈ X.image (fun p => p k),
      (E.filter (fun e => f e = t)).card < (X.filter (fun p => p k = t)).card := by
    intro t ht
    obtain ⟨w, hw, hwk⟩ := houtside t ht
    obtain ⟨a, ha, hat⟩ := Finset.mem_image.mp ht
    apply coordinate_fibre_card_lt X i j k hcover hglobal t w hw hwk
      ⟨a, Finset.mem_filter.mpr ⟨ha, hat⟩⟩ _ K hK
    · intro a b he
      obtain ⟨he, het⟩ := Finset.mem_filter.mp he
      obtain ⟨ha, hb, hab, hk⟩ := hends a b he
      have hat : a k = t := (hf a b hk).symm.trans het
      exact ⟨ha, hb, hab, hat, hk.symm.trans hat⟩
    · intro a b he
      exact hprod a b (Finset.mem_filter.mp he).1
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  have hcardX : X.card = ∑ t ∈ X.image (fun p => p k),
      (X.filter (fun p => p k = t)).card :=
    Finset.card_eq_sum_card_fiberwise (fun p hp => Finset.mem_image.mpr ⟨p, hp, rfl⟩)
  rw [hcardX]
  exact Finset.sum_lt_sum_of_nonempty (hX.image (fun p => p k)) hsum

/-- An affine full-span coordinate set is not contained in any coordinate fibre. -/
theorem exists_coordinate_ne_of_affineSpan_eq_top
    (X : Finset (Fin 3 → ℚ)) (hspan : affineSpan ℚ (X : Set (Fin 3 → ℚ)) = ⊤)
    (k : Fin 3) (t : ℚ) : ∃ w ∈ X, w k ≠ t := by
  classical
  by_contra h
  push Not at h
  have hconstant : ∀ x ∈ affineSpan ℚ (X : Set (Fin 3 → ℚ)), x k = t := by
    intro x hx
    refine affineSpan_induction (p := fun y : Fin 3 → ℚ => y k = t) hx h ?_
    intro c u v w hu hv hw
    change c * (u k - v k) + w k = t
    rw [hu, hv, hw]
    ring
  have hx : (fun _ : Fin 3 => t + 1) ∈ affineSpan ℚ (X : Set (Fin 3 → ℚ)) := by
    rw [hspan]
    trivial
  have hfalse := hconstant _ hx
  norm_num at hfalse

/-- A realized support-two displacement has sparse original Plane multiplicity under
diagonal containment and the explicit collision-free-to-diameter premise. The proof
counts each coordinate fibre and sums those strict bounds. -/
theorem multiplicity_lt_card_of_support_two
    (B : (Fin 3 → ℚ) →ₗ[ℚ] Plane) (hB : Function.Injective B)
    (X : Finset (Fin 3 → ℚ)) (hspan : affineSpan ℚ (X : Set (Fin 3 → ℚ)) = ⊤)
    (hdiag : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, ∀ d ∈ X,
      ‖B (a - b)‖ = ‖B (c - d)‖ →
      ∀ i j, i ≠ j → (a - b) i * (a - b) j = (c - d) i * (c - d) j)
    (hfreeDiameter : ∀ a ∈ X, ∀ b ∈ X, a ≠ b →
      (∀ c ∈ X, ∀ d ∈ X, ‖B (a - b)‖ = ‖B (c - d)‖ →
        c - d = a - b ∨ c - d = -(a - b)) →
      ∀ c ∈ X, ∀ d ∈ X, ‖B (c - d)‖ ≤ ‖B (a - b)‖)
    (a b : Fin 3 → ℚ) (ha : a ∈ X) (hb : b ∈ X)
    (i j k : Fin 3) (hcover : ∀ l, l = i ∨ l = j ∨ l = k)
    (hik : i ≠ k) (hi : (a - b) i ≠ 0) (hj : (a - b) j ≠ 0)
    (hk : (a - b) k = 0) :
    Erdos132.TwoInteriorCircle.multiplicity (X.image B) ‖B (a - b)‖ < X.card := by
  classical
  rw [multiplicity_image_eq_card_filter B hB]
  let E := (pairs X).filter (fun e => pairDist (Sym2.map B e) = ‖B (a - b)‖)
  have hedge : ∀ c d, s(c, d) ∈ E →
      c ∈ X ∧ d ∈ X ∧ c ≠ d ∧
      (a - b) i * (a - b) j = (c - d) i * (c - d) j ∧ c k = d k := by
    intro c d he
    obtain ⟨he, hdist⟩ := Finset.mem_filter.mp he
    obtain ⟨hc, hd, hcd⟩ := (mk_mem_pairs X c d).mp he
    change dist (B c) (B d) = ‖B (a - b)‖ at hdist
    have hnorm : ‖B (a - b)‖ = ‖B (c - d)‖ := by
      simpa only [dist_eq_norm, map_sub] using hdist.symm
    have hp := hdiag a ha b hb c hc d hd hnorm
    have hij : i ≠ j := by
      intro hij
      subst j
      rcases hcover k with h | h | h
      · exact hik h.symm
      · exact hik h.symm
      · have hcover' := hcover
        have hthird : ∃ l : Fin 3, l ≠ i ∧ l ≠ k := by
          fin_cases i <;> fin_cases k <;> decide
        obtain ⟨l, hli, hlk⟩ := hthird
        rcases hcover' l with h | h | h
        · exact hli h
        · exact hli h
        · exact hlk h
    have hprod := hp i j hij
    have hci : (c - d) i ≠ 0 := (mul_ne_zero_iff.mp
      (hprod.symm.trans_ne (mul_ne_zero hi hj))).1
    have hzero := hp i k hik
    rw [hk, mul_zero] at hzero
    have hck : (c - d) k = 0 := (mul_eq_zero.mp hzero.symm).resolve_left hci
    exact ⟨hc, hd, hcd, hprod, sub_eq_zero.mp hck⟩
  apply coordinate_edges_card_lt X ⟨a, ha⟩ i j k hcover
    (fun c hc d hd e he f hf =>
      full_support_pair_unique B hB X hdiag hfreeDiameter c d e f hc hd he hf)
    (fun t _ => exists_coordinate_ne_of_affineSpan_eq_top X hspan k t)
    E ((a - b) i * (a - b) j) (mul_ne_zero hi hj)
  · intro c d he
    obtain ⟨hc, hd, hcd, _, hck⟩ := hedge c d he
    exact ⟨hc, hd, hcd, hck⟩
  · intro c d he
    exact (hedge c d he).2.2.2.1.symm

/-- A full-support realized displacement has multiplicity at most one under the
explicit collision-free-to-diameter bridge. This counts original Plane pairs. -/
theorem multiplicity_le_one_of_full_support
    (B : (Fin 3 → ℚ) →ₗ[ℚ] Plane) (hB : Function.Injective B)
    (X : Finset (Fin 3 → ℚ))
    (hdiag : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, ∀ d ∈ X,
      ‖B (a - b)‖ = ‖B (c - d)‖ →
      ∀ i j, i ≠ j → (a - b) i * (a - b) j = (c - d) i * (c - d) j)
    (hfreeDiameter : ∀ a ∈ X, ∀ b ∈ X, a ≠ b →
      (∀ c ∈ X, ∀ d ∈ X, ‖B (a - b)‖ = ‖B (c - d)‖ →
        c - d = a - b ∨ c - d = -(a - b)) →
      ∀ c ∈ X, ∀ d ∈ X, ‖B (c - d)‖ ≤ ‖B (a - b)‖)
    (a b : Fin 3 → ℚ) (ha : a ∈ X) (hb : b ∈ X)
    (hsupp : ∀ i, (a - b) i ≠ 0) :
    Erdos132.TwoInteriorCircle.multiplicity (X.image B) ‖B (a - b)‖ ≤ 1 := by
  classical
  rw [multiplicity_image_eq_card_filter B hB]
  have hab : a ≠ b := by intro h; exact hsupp 0 (by simp [h])
  have hfree := full_support_collision_free B X hdiag a b ha hb hsupp
  have hmax := hfreeDiameter a ha b hb hab hfree
  have heq : ∀ e ∈ (pairs X).filter (fun e => pairDist (Sym2.map B e) = ‖B (a - b)‖),
      e = s(a, b) := by
    intro e he
    induction e using Sym2.ind with
    | _ c d =>
      obtain ⟨he, hdist⟩ := Finset.mem_filter.mp he
      obtain ⟨hc, hd, hcd⟩ := (mk_mem_pairs X c d).mp he
      change dist (B c) (B d) = ‖B (a - b)‖ at hdist
      have hnorm : ‖B (a - b)‖ = ‖B (c - d)‖ := by
        simpa only [dist_eq_norm, map_sub] using hdist.symm
      exact (pair_eq_of_antipodal_of_diameter B hB X a b c d ha hb hc hd hmax
        (hfree c hc d hd hnorm)).symm
  exact Finset.card_le_one.mpr (fun e he f hf => (heq e he).trans (heq f hf).symm)

/-- A three-coordinate rational vector is axial, support-two, or full-support. -/
theorem coordinate_support_trichotomy (u : Fin 3 → ℚ) :
    (∀ i j, i ≠ j → u i = 0 ∨ u j = 0) ∨
    (∃ i j k : Fin 3, (∀ l, l = i ∨ l = j ∨ l = k) ∧
      i ≠ k ∧ u i ≠ 0 ∧ u j ≠ 0 ∧ u k = 0) ∨
    (∀ i, u i ≠ 0) := by
  classical
  by_cases hfull : ∀ i, u i ≠ 0
  · exact Or.inr (Or.inr hfull)
  by_cases haxis : ∀ i j, i ≠ j → u i = 0 ∨ u j = 0
  · exact Or.inl haxis
  push Not at haxis
  obtain ⟨i, j, hij, hi, hj⟩ := haxis
  have hthird : ∃ k : Fin 3, (∀ l, l = i ∨ l = j ∨ l = k) ∧ i ≠ k := by
    fin_cases i <;> fin_cases j <;> simp_all +decide
  obtain ⟨k, hcover, hik⟩ := hthird
  have hk : u k = 0 := by
    by_contra hk
    apply hfull
    intro l
    rcases hcover l with h | h | h
    · simpa only [h] using hi
    · simpa only [h] using hj
    · simpa only [h] using hk
  exact Or.inr (Or.inl ⟨i, j, k, hcover, hik, hi, hj, hk⟩)

/-- Two vectors supported on at most one coordinate share a zero coordinate in rank three. -/
theorem exists_shared_zero_of_axis (u v : Fin 3 → ℚ)
    (hu : ∀ i j, i ≠ j → u i = 0 ∨ u j = 0)
    (hv : ∀ i j, i ≠ j → v i = 0 ∨ v j = 0) :
    ∃ k, u k = 0 ∧ v k = 0 := by
  have hu01 := hu 0 1 (by decide)
  have hu02 := hu 0 2 (by decide)
  have hu12 := hu 1 2 (by decide)
  have hv01 := hv 0 1 (by decide)
  have hv02 := hv 0 2 (by decide)
  have hv12 := hv 1 2 (by decide)
  have hz : (u 0 = 0 ∧ v 0 = 0) ∨ (u 1 = 0 ∧ v 1 = 0) ∨ (u 2 = 0 ∧ v 2 = 0) := by
    tauto
  rcases hz with h | h | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩

/-- Full affine rank three forces a support-two edge when full-support edges are
globally unique. This supplies the load-bearing support case without a simplex API. -/
theorem exists_support_two_of_full_span
    (X : Finset (Fin 3 → ℚ)) (hn : 3 ≤ X.card)
    (hspan : affineSpan ℚ (X : Set (Fin 3 → ℚ)) = ⊤)
    (hglobal : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, ∀ d ∈ X,
      (∀ l, (a - b) l ≠ 0) → (∀ l, (c - d) l ≠ 0) → s(a, b) = s(c, d)) :
    ∃ a ∈ X, ∃ b ∈ X, ∃ i j k : Fin 3,
      (∀ l, l = i ∨ l = j ∨ l = k) ∧ i ≠ k ∧
      (a - b) i ≠ 0 ∧ (a - b) j ≠ 0 ∧ (a - b) k = 0 := by
  classical
  by_contra htwo
  have haxis_of_not_full : ∀ a ∈ X, ∀ b ∈ X,
      (¬ ∀ l, (a - b) l ≠ 0) →
      ∀ i j, i ≠ j → (a - b) i = 0 ∨ (a - b) j = 0 := by
    intro a ha b hb hnot
    rcases coordinate_support_trichotomy (a - b) with haxis | htwo' | hfull
    · exact haxis
    · exact False.elim (htwo ⟨a, ha, b, hb, htwo'⟩)
    · exact False.elim (hnot hfull)
  have hnotfull : ∀ a ∈ X, ∀ b ∈ X, ¬ ∀ l, (a - b) l ≠ 0 := by
    intro a ha b hb hfull
    have hab : a ≠ b := by intro h; exact hfull 0 (by simp [h])
    have hsmall : ({a, b} : Finset (Fin 3 → ℚ)).card < X.card := by
      have hle := Finset.card_insert_le a ({b} : Finset (Fin 3 → ℚ))
      simp only [Finset.card_singleton] at hle
      omega
    obtain ⟨c, hc, hcab⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
    have hca : c ≠ a := fun h => hcab (by simp [h])
    have hcb : c ≠ b := fun h => hcab (by simp [h])
    have hac : ¬ ∀ l, (a - c) l ≠ 0 := by
      intro hac
      rcases Sym2.eq_iff.mp (hglobal a ha b hb a ha c hc hfull hac) with h | h
      · exact hcb h.2.symm
      · exact hca h.1.symm
    have hbc : ¬ ∀ l, (b - c) l ≠ 0 := by
      intro hbc
      rcases Sym2.eq_iff.mp (hglobal a ha b hb b hb c hc hfull hbc) with h | h
      · exact hab h.1
      · exact hca h.1.symm
    obtain ⟨k, hak, hbk⟩ := exists_shared_zero_of_axis (a - c) (b - c)
      (haxis_of_not_full a ha c hc hac) (haxis_of_not_full b hb c hc hbc)
    apply hfull k
    simp only [Pi.sub_apply] at hak hbk ⊢
    linarith
  have haxis : ∀ a ∈ X, ∀ b ∈ X, ∀ i j,
      i ≠ j → (a - b) i = 0 ∨ (a - b) j = 0 := by
    intro a ha b hb
    exact haxis_of_not_full a ha b hb (hnotfull a ha b hb)
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
  obtain ⟨b, hb, hb0⟩ := exists_coordinate_ne_of_affineSpan_eq_top X hspan 0 (a 0)
  obtain ⟨c, hc, hc1⟩ := exists_coordinate_ne_of_affineSpan_eq_top X hspan 1 (a 1)
  have hab0 : (a - b) 0 ≠ 0 := by simpa only [Pi.sub_apply, sub_ne_zero] using hb0.symm
  have hac1 : (a - c) 1 ≠ 0 := by simpa only [Pi.sub_apply, sub_ne_zero] using hc1.symm
  have hab1 := (haxis a ha b hb 0 1 (by decide)).resolve_left hab0
  have hac0 := (haxis a ha c hc 0 1 (by decide)).resolve_right hac1
  rcases haxis b hb c hc 0 1 (by decide) with hbc0 | hbc1
  · apply hb0
    simp only [Pi.sub_apply] at hac0 hbc0
    linarith
  · apply hc1
    simp only [Pi.sub_apply] at hab1 hbc1
    linarith

/-- The explicit sparse-to-diameter implication rules out the diagonal collision
regime at affine rank three. All support and multiplicity bounds are proved above;
no forest bound, fibre bound, or simplex premise is assumed. -/
theorem false_of_diagonal_of_sparse_is_diameter
    (B : (Fin 3 → ℚ) →ₗ[ℚ] Plane) (hB : Function.Injective B)
    (X : Finset (Fin 3 → ℚ)) (hn : 3 ≤ X.card)
    (hspan : affineSpan ℚ (X : Set (Fin 3 → ℚ)) = ⊤)
    (hdiag : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, ∀ d ∈ X,
      ‖B (a - b)‖ = ‖B (c - d)‖ →
      ∀ i j, i ≠ j → (a - b) i * (a - b) j = (c - d) i * (c - d) j)
    (hN1 : ∀ a ∈ X, ∀ b ∈ X, a ≠ b →
      Erdos132.TwoInteriorCircle.multiplicity (X.image B) ‖B (a - b)‖ ≤ X.card →
      ∀ c ∈ X, ∀ d ∈ X, ‖B (c - d)‖ ≤ ‖B (a - b)‖) : False := by
  classical
  have hfreeDiameter : ∀ a ∈ X, ∀ b ∈ X, a ≠ b →
      (∀ c ∈ X, ∀ d ∈ X, ‖B (a - b)‖ = ‖B (c - d)‖ →
        c - d = a - b ∨ c - d = -(a - b)) →
      ∀ c ∈ X, ∀ d ∈ X, ‖B (c - d)‖ ≤ ‖B (a - b)‖ := by
    intro a ha b hb hab hfree
    apply hN1 a ha b hb hab
    exact (RationalRankThreeNegation.multiplicity_lt_card_of_collision_free
      B hB X a b ha hb hab (fun c hc d hd heq => hfree c hc d hd heq.symm)).le
  have hglobal : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, ∀ d ∈ X,
      (∀ l, (a - b) l ≠ 0) → (∀ l, (c - d) l ≠ 0) → s(a, b) = s(c, d) := by
    intro a ha b hb c hc d hd
    exact full_support_pair_unique B hB X hdiag hfreeDiameter a b c d ha hb hc hd
  obtain ⟨a, ha, b, hb, i, j, k, hcover, hik, hi, hj, hk⟩ :=
    exists_support_two_of_full_span X hn hspan hglobal
  have hab : a ≠ b := by intro h; exact hi (by simp [h])
  have habsparse := multiplicity_lt_card_of_support_two B hB X hspan hdiag
    hfreeDiameter a b ha hb i j k hcover hik hi hj hk
  have hmaxab := hN1 a ha b hb hab habsparse.le
  have hnonaxis_max : ∀ c ∈ X, ∀ d ∈ X,
      (¬ ∀ l m, l ≠ m → (c - d) l = 0 ∨ (c - d) m = 0) →
      ‖B (c - d)‖ = ‖B (a - b)‖ := by
    intro c hc d hd hnonaxis
    have hcd : c ≠ d := by
      intro h
      apply hnonaxis
      intro l m _
      simp [h]
    have hsparse : Erdos132.TwoInteriorCircle.multiplicity (X.image B) ‖B (c - d)‖ ≤ X.card := by
      rcases coordinate_support_trichotomy (c - d) with haxis | htwo | hfull
      · exact False.elim (hnonaxis haxis)
      · obtain ⟨l, m, n, hcov, hln, hl, hm, hnzero⟩ := htwo
        exact (multiplicity_lt_card_of_support_two B hB X hspan hdiag hfreeDiameter
          c d hc hd l m n hcov hln hl hm hnzero).le
      · exact (multiplicity_le_one_of_full_support B hB X hdiag hfreeDiameter
          c d hc hd hfull).trans (by omega)
    exact le_antisymm (hmaxab c hc d hd) (hN1 c hc d hd hcd hsparse a ha b hb)
  have hcross : ∀ c ∈ X, ∀ d ∈ X, c k ≠ d k → c i = d i := by
    intro c hc d hd hck
    have haxis : ∀ l m, l ≠ m → (c - d) l = 0 ∨ (c - d) m = 0 := by
      by_contra hnonaxis
      have heq := hnonaxis_max c hc d hd hnonaxis
      have hp := hdiag a ha b hb c hc d hd heq.symm
      have hij : i ≠ j := by
        intro hij
        subst j
        have hthird : ∃ l : Fin 3, l ≠ i ∧ l ≠ k := by
          fin_cases i <;> fin_cases k <;> decide
        obtain ⟨l, hli, hlk⟩ := hthird
        rcases hcover l with h | h | h
        · exact hli h
        · exact hli h
        · exact hlk h
      have hprod := hp i j hij
      have hci : (c - d) i ≠ 0 := (mul_ne_zero_iff.mp
        (hprod.symm.trans_ne (mul_ne_zero hi hj))).1
      have hzero := hp i k hik
      rw [hk, mul_zero] at hzero
      have hckzero : (c - d) k = 0 := (mul_eq_zero.mp hzero.symm).resolve_left hci
      exact hck (sub_eq_zero.mp hckzero)
    have hcki : (c - d) k ≠ 0 := sub_ne_zero.mpr hck
    exact sub_eq_zero.mp ((haxis i k hik).resolve_right hcki)
  obtain ⟨w, hw, hwk⟩ := exists_coordinate_ne_of_affineSpan_eq_top X hspan k (a k)
  have hwi : w i = a i := hcross w hw a ha hwk
  have hconstant : ∀ p ∈ X, p i = a i := by
    intro p hp
    by_cases hpk : p k = a k
    · have hpw : p k ≠ w k := by rw [hpk]; exact hwk.symm
      exact (hcross p hp w hw hpw).trans hwi
    · exact hcross p hp a ha hpk
  obtain ⟨p, hp, hpi⟩ := exists_coordinate_ne_of_affineSpan_eq_top X hspan i (a i)
  exact hpi (hconstant p hp)

/-- Diagonal containment of every realized equal-length collision gives two
original Plane lengths of multiplicity at most the vertex count. The sole unpaid
upstream premise is the general Plane diameter-multiplicity bound. -/
theorem twoSparseDistances_of_diagonal
    (B : (Fin 3 → ℚ) →ₗ[ℚ] Plane) (hB : Function.Injective B)
    (X : Finset (Fin 3 → ℚ)) (hn : 3 ≤ X.card)
    (hspan : affineSpan ℚ (X : Set (Fin 3 → ℚ)) = ⊤)
    (hdiag : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, ∀ d ∈ X,
      ‖B (a - b)‖ = ‖B (c - d)‖ →
      ∀ i j, i ≠ j → (a - b) i * (a - b) j = (c - d) i * (c - d) j)
    (hdiam : Erdos132.TwoInteriorCircle.multiplicity (X.image B)
      (Metric.diam (X.image B : Set Plane)) ≤ X.card) :
    RationalRankThree.TwoSparseDistances (X.image B) := by
  by_contra hnot
  apply false_of_diagonal_of_sparse_is_diameter B hB X hn hspan hdiag
  intro a ha b hb hab hcount
  exact RationalRankThreeNegation.coordinate_sparse_is_diameter B hB X (by omega)
    hnot hdiam a b ha hb hab hcount

end Erdos132.RationalRankThreeDiagonal
