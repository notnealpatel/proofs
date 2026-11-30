/-
# Bounded positive blocks in A400000

Strict clearance prevents three occurrences of a common maximum in a positive
interval.  Splitting a bounded block into three equal subblocks then gives the
ternary length bound.
-/
module

public import Combinatorics.A400000GreedyVisibility

public section

set_option autoImplicit false

namespace Candidates.A400000GreedyVisibility

private theorem prefixTerms_getD {n i : ℕ} (hi : i < n) :
    (prefixTerms n).getD i 0 = term i := by
  rw [prefixTerms_eq, List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

/-- Three points of the same height cannot occur when everything between the
first and last point is no higher. -/
private theorem no_three_equal_interval_max {x y z H : ℕ}
    (hx : 1 ≤ x) (hxy : x < y) (hyz : y < z)
    (hbound : ∀ t, x ≤ t → t ≤ z → a t ≤ H)
    (hex : a x = H) (hey : a y = H) (hez : a z = H) : False := by
  have hxz : x - 1 < z - 1 := by omega
  have hzpos : 0 < z - 1 := by omega
  have hvisible : Visible (prefixTerms (z - 1)) (nextHeight (prefixTerms (z - 1)))
      (x - 1) := by
    refine ⟨by simpa using hxz, ?_⟩
    intro k hkx hkz
    simp only [prefixTerms_length] at hkz ⊢
    have hkterm : term k ≤ H := by
      have hb := hbound (k + 1) (by omega) (by omega)
      simpa [a] using hb
    have hxterm : term (x - 1) = H := by simpa [a] using hex
    have hzterm : term (z - 1) = H := by simpa [a] using hez
    rw [prefixTerms_getD (by omega : k < z - 1),
      prefixTerms_getD (by omega : x - 1 < z - 1)]
    change
      (((z - 1 : ℕ) : ℤ) - ((x - 1 : ℕ) : ℤ)) * (term k : ℤ) ≤
        (((z - 1 : ℕ) : ℤ) - (k : ℤ)) * (term (x - 1) : ℤ) +
          ((k : ℤ) - ((x - 1 : ℕ) : ℤ)) * (term (z - 1) : ℤ)
    rw [hxterm, hzterm]
    have hktermZ : (term k : ℤ) ≤ (H : ℤ) := by exact_mod_cast hkterm
    have hkleft : (0 : ℤ) ≤ (k : ℤ) - ((x - 1 : ℕ) : ℤ) := by omega
    have hkright : (0 : ℤ) ≤ ((z - 1 : ℕ) : ℤ) - (k : ℤ) := by omega
    nlinarith
  have hstrict := selected_strict_clearance (prefixTerms (z - 1))
    (by simpa using hzpos) hvisible (i := x - 1) (k := y - 1)
    (by omega) (by simp; omega)
  simp only [prefixTerms_length] at hstrict
  rw [prefixTerms_getD (by omega : x - 1 < z - 1),
    prefixTerms_getD (by omega : y - 1 < z - 1)] at hstrict
  have hxterm : term (x - 1) = H := by simpa [a] using hex
  have hyterm : term (y - 1) = H := by simpa [a] using hey
  have hzterm : term (z - 1) = H := by simpa [a] using hez
  change
    (((z - 1 : ℕ) : ℤ) - ((x - 1 : ℕ) : ℤ)) * (term (y - 1) : ℤ) <
      (((z - 1 : ℕ) : ℤ) - ((y - 1 : ℕ) : ℤ)) * (term (x - 1) : ℤ) +
        (((y - 1 : ℕ) : ℤ) - ((x - 1 : ℕ) : ℤ)) * (term (z - 1) : ℤ)
    at hstrict
  rw [hxterm, hyterm, hzterm] at hstrict
  nlinarith

private theorem bounded_positive_block_length_le :
    ∀ M p L : ℕ, 2 ≤ p →
      (∀ t, p ≤ t → t < p + L → a t ≤ M) → L ≤ 3 ^ M - 1 := by
  intro M
  induction M with
  | zero =>
      intro p L hp hb
      have hL : L = 0 := by
        by_contra hne
        have hterm := term_pos (n := p - 1) (by omega)
        have hap : a p ≤ 0 := hb p (by omega) (by omega)
        have haeq : a p = term (p - 1) := by rfl
        omega
      simp [hL]
  | succ M ih =>
      intro p L hp hb
      by_contra hnot
      have hpowpos : 0 < 3 ^ M := Nat.pow_pos (by omega)
      have hlong : 3 ^ (M + 1) ≤ L := by omega
      let d := 3 ^ M
      have hdpos : 0 < d := by
        simp only [d]
        exact hpowpos
      have hthree : 3 ^ (M + 1) = d + d + d := by
        simp [d, pow_succ]
        omega
      have h3dL : d + d + d ≤ L := by simpa [hthree] using hlong
      have find_large : ∀ q, p ≤ q → q + d ≤ p + L →
          ∃ t, q ≤ t ∧ t < q + d ∧ M < a t := by
        intro q hpq hqL
        by_contra hexists
        push Not at hexists
        have hsub : ∀ t, q ≤ t → t < q + d → a t ≤ M := by
          intro t hqt ht
          exact hexists t hqt ht
        have hi := ih q d (by omega) hsub
        omega
      obtain ⟨t₀, ht₀l, ht₀r, ht₀M⟩ :=
        find_large p (by omega) (by omega)
      obtain ⟨t₁, ht₁l, ht₁r, ht₁M⟩ :=
        find_large (p + d) (by omega) (by omega)
      obtain ⟨t₂, ht₂l, ht₂r, ht₂M⟩ :=
        find_large (p + d + d) (by omega) (by omega)
      have ht₀b : a t₀ ≤ M + 1 := hb t₀ (by omega) (by omega)
      have ht₁b : a t₁ ≤ M + 1 := hb t₁ (by omega) (by omega)
      have ht₂b : a t₂ ≤ M + 1 := hb t₂ (by omega) (by omega)
      have heq₀ : a t₀ = M + 1 := by omega
      have heq₁ : a t₁ = M + 1 := by omega
      have heq₂ : a t₂ = M + 1 := by omega
      exact no_three_equal_interval_max (x := t₀) (y := t₁) (z := t₂)
        (H := M + 1) (by omega) (by omega) (by omega)
        (fun t ht₀t htt₂ => hb t (by omega) (by omega)) heq₀ heq₁ heq₂

/-- A contiguous one-based block beginning after the initial zero and bounded
by `M` has at most `3^M - 1` entries. -/
theorem canonical_positive_block_length_le (M p L : ℕ) (hp : 2 ≤ p)
    (hb : ∀ t, p ≤ t → t < p + L → a t ≤ M) :
    L ≤ 3 ^ M - 1 := by
  exact bounded_positive_block_length_le M p L hp hb

end Candidates.A400000GreedyVisibility
