/-
# High-root geometry for finite A400000 prefixes

Prepending a root and translating every old height up by one preserves
internal visibility when the trial height is also translated. If the root is
visible, it contributes exactly one additional visible point. The final lemma
provides a sufficient height bound for root visibility already at height one.
-/
module

public import Combinatorics.A400000VisibilityBridge

public section

set_option autoImplicit false

namespace Candidates.A400000GreedyVisibility

private lemma map_add_one_getD (l : List ℕ) (k : ℕ) (hk : k < l.length) :
    (l.map (fun x => x + 1)).getD k 0 = l.getD k 0 + 1 := by
  have hkm : k < (l.map (fun x => x + 1)).length := by simpa
  rw [List.getD_eq_getElem _ _ hkm, List.getD_eq_getElem _ _ hk]
  simp

/-- Internal visibility is invariant under simultaneous horizontal and
vertical translation; the external root cannot intervene between internal
points and the observer. -/
theorem highRoot_visible_internal (l : List ℕ) (H h j : ℕ) :
    Visible (H :: l.map (fun x => x + 1)) (h + 1) (j + 1) ↔ Visible l h j := by
  constructor
  · rintro ⟨hj, hv⟩
    have hj' : j < l.length := by simpa using hj
    refine ⟨hj', ?_⟩
    intro k hjk hkl
    have hs := hv (k + 1) (by omega) (by simpa using hkl)
    simp only [List.length_cons, List.length_map, List.getD_cons_succ] at hs
    rw [map_add_one_getD l k hkl, map_add_one_getD l j hj'] at hs
    norm_num at hs
    simp only [List.getD_eq_getElem?_getD] at hs ⊢
    nlinarith
  · rintro ⟨hj, hv⟩
    refine ⟨by simpa using hj, ?_⟩
    intro k hjk hkl
    obtain ⟨k, rfl⟩ : ∃ q, k = q + 1 := by
      use k - 1
      omega
    have hs := hv k (by omega) (by simpa using hkl)
    simp only [List.length_cons, List.length_map, List.getD_cons_succ]
    rw [map_add_one_getD l k (by simpa using hkl), map_add_one_getD l j hj]
    norm_num
    simp only [List.getD_eq_getElem?_getD] at hs ⊢
    nlinarith

/-- Split the visible indices into the visible root and the translated
internal visible indices. Root visibility is an essential premise. -/
theorem highRoot_count (l : List ℕ) (H h : ℕ)
    (hroot : Visible (H :: l.map (fun x => x + 1)) (h + 1) 0) :
    count (H :: l.map (fun x => x + 1)) (h + 1) = count l h + 1 := by
  classical
  have hset : visibleIndices (H :: l.map (fun x => x + 1)) (h + 1) =
      insert 0 ((visibleIndices l h).image Nat.succ) := by
    ext i
    cases i with
    | zero => simp [mem_visibleIndices, hroot]
    | succ i => simp [mem_visibleIndices, highRoot_visible_internal]
  unfold count
  rw [hset]
  rw [Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ Nat.succ_injective]

/-- The pointwise root-height bound suffices at trial height one. At internal
position `k + 1`, the required estimate follows from
`l.length + 1 ≤ (l.length - k) * (k + 2)` (computed in integers). -/
theorem highRoot_visible_root (l : List ℕ) (H : ℕ) (hH : 1 ≤ H)
    (hbound : ∀ k, k < l.length → 1 + (k + 2) * l.getD k 0 ≤ H) :
    Visible (H :: l.map (fun x => x + 1)) 1 0 := by
  have hHZ : (1 : ℤ) ≤ (H : ℤ) := by exact_mod_cast hH
  refine ⟨by simp, ?_⟩
  intro t ht htn
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := by
    use t - 1
    omega
  have hk : k < l.length := by simpa using htn
  have hb := hbound k hk
  have hbZ : (1 : ℤ) + ((k : ℤ) + 2) * (l.getD k 0 : ℤ) ≤ (H : ℤ) := by
    exact_mod_cast hb
  have hkZ : (k : ℤ) + 1 ≤ (l.length : ℤ) + 1 := by
    exact_mod_cast (show k + 1 ≤ l.length + 1 by omega)
  have hleft : (0 : ℤ) ≤ (l.length : ℤ) + 1 - ((k : ℤ) + 1) :=
    sub_nonneg.mpr hkZ
  have hmul := mul_le_mul_of_nonneg_left hbZ hleft
  have hgap : (0 : ℤ) ≤ (l.length : ℤ) - (k : ℤ) - 1 := by
    omega
  have hkone : (0 : ℤ) ≤ (k : ℤ) + 1 := by positivity
  have hfactor : (l.length : ℤ) + 1 ≤
      ((l.length : ℤ) - ((k : ℤ) + 1) + 1) * ((k : ℤ) + 2) := by
    nlinarith [mul_nonneg hkone hgap]
  have ha : (0 : ℤ) ≤ (l.getD k 0 : ℤ) := by positivity
  have hamul := mul_le_mul_of_nonneg_right hfactor ha
  simp only [List.length_cons, List.length_map, List.getD_cons_succ,
    List.getD_cons_zero]
  rw [map_add_one_getD l k hk]
  norm_num
  simp only [List.getD_eq_getElem?_getD] at hbZ hmul hamul ⊢
  nlinarith [hHZ]

end Candidates.A400000GreedyVisibility
