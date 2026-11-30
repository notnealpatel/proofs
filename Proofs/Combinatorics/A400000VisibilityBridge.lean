/-
# Consecutive visible neighbors in A400000 prefixes

Background: Froese–Renken, arXiv:1911.05012, §1.2, on terrain visibility.
The statements here are proved directly for the weak (collinearity-counting)
visibility predicate in `A400000GreedyVisibility`. No greedy-prefix assumption
is needed: consecutive visible neighbors from any observer see one another,
and every point strictly between them lies strictly below their chord.
-/
module

public import Combinatorics.A400000GreedyVisibility

@[expose] public section

set_option autoImplicit false

namespace Candidates.A400000GreedyVisibility

/-- Observer slope, with positive denominator at every previous index. Rational
arithmetic is auxiliary; the visibility and clearance statements are in `ℤ`. -/
def observerSlope (l : List ℕ) (h i : ℕ) : ℚ :=
  ((h : ℚ) - (l.getD i 0 : ℚ)) / ((l.length : ℚ) - (i : ℚ))

/-- A previous point is visible exactly when its observer slope is a weak
minimum among that index and all later previous indices. -/
theorem visible_iff_observerSlope (l : List ℕ) (h : ℕ) {i : ℕ}
    (hi : i < l.length) :
    Visible l h i ↔ ∀ k, i < k → k < l.length →
      observerSlope l h i ≤ observerSlope l h k := by
  have hipos : (0 : ℚ) < (l.length : ℚ) - (i : ℚ) :=
    sub_pos.mpr (by exact_mod_cast hi)
  constructor
  · intro hv k hik hkn
    have hkpos : (0 : ℚ) < (l.length : ℚ) - (k : ℚ) :=
      sub_pos.mpr (by exact_mod_cast hkn)
    rw [observerSlope, observerSlope, div_le_div_iff₀ hipos hkpos]
    have hvq : ((l.length : ℚ) - (i : ℚ)) * (l.getD k 0 : ℚ) ≤
        ((l.length : ℚ) - (k : ℚ)) * (l.getD i 0 : ℚ) +
          ((k : ℚ) - (i : ℚ)) * (h : ℚ) := by
      exact_mod_cast hv.2 k hik hkn
    nlinarith
  · intro hv
    refine ⟨hi, ?_⟩
    intro k hik hkn
    have hkpos : (0 : ℚ) < (l.length : ℚ) - (k : ℚ) :=
      sub_pos.mpr (by exact_mod_cast hkn)
    have hs := hv k hik hkn
    rw [observerSlope, observerSlope, div_le_div_iff₀ hipos hkpos] at hs
    have hvq : ((l.length : ℚ) - (i : ℚ)) * (l.getD k 0 : ℚ) ≤
        ((l.length : ℚ) - (k : ℚ)) * (l.getD i 0 : ℚ) +
          ((k : ℚ) - (i : ℚ)) * (h : ℚ) := by nlinarith
    exact_mod_cast hvq

/-- If `c` is visible and no index in `(b,c)` is visible, every observer slope
in that interval is strictly above the slope at `c`. The proof follows a
strictly later witness to nonvisibility, so the finite induction terminates. -/
theorem observerSlope_lt_between (l : List ℕ) (h : ℕ) {b c : ℕ}
    (hc : Visible l h c)
    (hgap : ∀ k, b < k → k < c → ¬ Visible l h k) {k : ℕ}
    (hbk : b < k) (hkc : k < c) :
    observerSlope l h c < observerSlope l h k := by
  have aux : ∀ d : ℕ, ∀ k : ℕ, l.length - k = d → b < k → k < c →
      observerSlope l h c < observerSlope l h k := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro k hdiff hbk hkc
      have hkn : k < l.length := lt_trans hkc hc.1
      have hnot : ¬ ∀ j, k < j → j < l.length →
          observerSlope l h k ≤ observerSlope l h j := by
        intro hv
        exact hgap k hbk hkc ((visible_iff_observerSlope l h hkn).2 hv)
      push Not at hnot
      obtain ⟨j, hkj, hjn, hq⟩ := hnot
      rcases lt_trichotomy j c with hjc | rfl | hcj
      · exact lt_trans (ih (l.length - j) (by omega) j rfl (by omega) hjc) hq
      · exact hq
      · exact lt_of_le_of_lt ((visible_iff_observerSlope l h hc.1).1 hc j hcj hjn) hq
  exact aux (l.length - k) k rfl hbk hkc

/-- Consecutive visible neighbors from an arbitrary observer have all interior
points strictly below their joining chord. This integer determinant statement
is strict; it does not assert a vertical clearance of one unit. -/
theorem consecutive_visible_strict_chord (l : List ℕ) (h : ℕ) {b c k : ℕ}
    (hb : Visible l h b) (hc : Visible l h c)
    (hgap : ∀ j, b < j → j < c → ¬ Visible l h j)
    (hbk : b < k) (hkc : k < c) :
    ((c : ℤ) - (b : ℤ)) * (l.getD k 0 : ℤ) <
      ((c : ℤ) - (k : ℤ)) * (l.getD b 0 : ℤ) +
        ((k : ℤ) - (b : ℤ)) * (l.getD c 0 : ℤ) := by
  have hbc : b < c := lt_trans hbk hkc
  have hkn : k < l.length := lt_trans hkc hc.1
  have hbpos : (0 : ℚ) < (l.length : ℚ) - (b : ℚ) := by
    have : (b : ℚ) < (l.length : ℚ) := by exact_mod_cast hb.1
    linarith
  have hcpos : (0 : ℚ) < (l.length : ℚ) - (c : ℚ) := by
    have : (c : ℚ) < (l.length : ℚ) := by exact_mod_cast hc.1
    linarith
  have hkpos : (0 : ℚ) < (l.length : ℚ) - (k : ℚ) := by
    have : (k : ℚ) < (l.length : ℚ) := by exact_mod_cast hkn
    linarith
  have hbcpos : (0 : ℚ) < (c : ℚ) - (b : ℚ) := by
    have : (b : ℚ) < (c : ℚ) := by exact_mod_cast hbc
    linarith
  have hckpos : (0 : ℚ) ≤ (c : ℚ) - (k : ℚ) := by
    have : (k : ℚ) < (c : ℚ) := by exact_mod_cast hkc
    linarith
  let q := observerSlope l h c
  have hqb : observerSlope l h b ≤ q :=
    (visible_iff_observerSlope l h hb.1).1 hb c hbc hc.1
  have hkq : q < observerSlope l h k := observerSlope_lt_between l h hc hgap hbk hkc
  rw [observerSlope, div_le_iff₀ hbpos] at hqb
  rw [observerSlope, lt_div_iff₀ hkpos] at hkq
  have habove : (h : ℚ) - ((l.length : ℚ) - (b : ℚ)) * q ≤ (l.getD b 0 : ℚ) := by
    linarith
  have hbelow : (l.getD k 0 : ℚ) < (h : ℚ) - ((l.length : ℚ) - (k : ℚ)) * q := by
    linarith
  have hcancel : q * ((l.length : ℚ) - (c : ℚ)) =
      (h : ℚ) - (l.getD c 0 : ℚ) :=
    div_mul_cancel₀ _ (ne_of_gt hcpos)
  have hceq : (h : ℚ) - ((l.length : ℚ) - (c : ℚ)) * q = (l.getD c 0 : ℚ) := by
    linarith
  have hchord : ((c : ℚ) - (b : ℚ)) * (l.getD k 0 : ℚ) <
      ((c : ℚ) - (k : ℚ)) * (l.getD b 0 : ℚ) +
        ((k : ℚ) - (b : ℚ)) * (l.getD c 0 : ℚ) := by
    calc
      _ < ((c : ℚ) - (b : ℚ)) *
          ((h : ℚ) - ((l.length : ℚ) - (k : ℚ)) * q) :=
        mul_lt_mul_of_pos_left hbelow hbcpos
      _ = ((c : ℚ) - (k : ℚ)) * ((h : ℚ) - ((l.length : ℚ) - (b : ℚ)) * q) +
          ((k : ℚ) - (b : ℚ)) * ((h : ℚ) - ((l.length : ℚ) - (c : ℚ)) * q) := by ring
      _ ≤ _ := by
        rw [hceq]
        exact add_le_add (mul_le_mul_of_nonneg_left habove hckpos) le_rfl
  exact_mod_cast hchord

/-- Consecutive visible neighbors from an arbitrary observer see each other.
Here `l.take c` has length exactly `c`, and its new observer height is `l[c]`. -/
theorem consecutive_visible_take (l : List ℕ) (h : ℕ) {b c : ℕ}
    (hbc : b < c) (hb : Visible l h b) (hc : Visible l h c)
    (hgap : ∀ k, b < k → k < c → ¬ Visible l h k) :
    Visible (l.take c) (l.getD c 0) b := by
  have hlen : (l.take c).length = c := by simp [List.length_take, Nat.min_eq_left hc.1.le]
  refine ⟨by omega, ?_⟩
  intro k hbk hklen
  have hkc : k < c := by omega
  have hbget : (l.take c).getD b 0 = l.getD b 0 := by
    simp [List.getD, List.getElem?_take_of_lt hbc]
  have hkget : (l.take c).getD k 0 = l.getD k 0 := by
    simp [List.getD, List.getElem?_take_of_lt hkc]
  rw [hlen, hbget, hkget]
  exact (consecutive_visible_strict_chord l h hb hc hgap hbk hkc).le

end Candidates.A400000GreedyVisibility
