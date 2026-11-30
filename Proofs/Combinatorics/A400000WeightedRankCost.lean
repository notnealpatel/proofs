/-
A weighted rank bound for distinct positive integer distances. Positions need
not be ordered: the proof bounds every rank prefix, then telescopes the weights.
-/
module

public import Mathlib

public section

set_option autoImplicit false

namespace Candidates.A400000GreedyVisibility

open scoped BigOperators
open Finset

private lemma twice_sum_one_add_range (n : ℕ) :
    2 * (∑ k ∈ Finset.range n, (1 + (k : ℤ))) = (n : ℤ) * ((n : ℤ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      push_cast
      nlinarith

private lemma two_mul_triangular_le_sum {n : ℕ} (v : Fin n → ℤ)
    (hv : ∀ i, 0 < v i) (hinj : Function.Injective v) :
    (n : ℤ) * ((n : ℤ) + 1) ≤ 2 * ∑ i : Fin n, v i := by
  classical
  let s : Finset ℤ := Finset.univ.image v
  have hs_card : s.card = n := by
    rw [show s = Finset.univ.image v by rfl,
      Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_fin]
  have hs_pos : ∀ x ∈ s, (1 : ℤ) ≤ x := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    have hi := hv i
    omega
  have hsmall := Finset.sum_range_le_sum (s := s) (c := (1 : ℤ)) hs_pos
  have hs_sum : ∑ x ∈ s, x = ∑ i : Fin n, v i := by
    simp [s, hinj]
  rw [hs_card, hs_sum] at hsmall
  nlinarith [twice_sum_one_add_range n]

private lemma weighted_prefix_identity (a : ℕ → ℤ) (n : ℕ) (B : ℤ) :
    (∑ p ∈ Finset.range n, a p * (B - (p : ℤ))) =
      (B - (n : ℤ)) * (∑ p ∈ Finset.range n, a p) +
        ∑ k ∈ Finset.range n, ∑ p ∈ Finset.range (k + 1), a p := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [Finset.sum_range_succ]
      rw [ih]
      push_cast
      have hsame :
          (∑ x ∈ Finset.range n, ∑ p ∈ Finset.range (x + 1), a p) =
            ∑ x ∈ Finset.range n, ((∑ p ∈ Finset.range x, a p) + a x) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [Finset.sum_range_succ]
      rw [hsame]
      ring

private lemma three_mul_sum_successive_products (n : ℕ) :
    3 * ∑ k ∈ Finset.range n,
        ((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) + 1) =
      (n : ℤ) * ((n : ℤ) + 1) * ((n : ℤ) + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      push_cast at ih ⊢
      nlinarith

/-- Distinct positive integer distances have at least the triangular weighted
cost at descending nonnegative rank weights. No monotonicity of `u` is needed. -/
theorem weighted_rank_cost (q : ℕ) (B : ℤ) (hB : (q : ℤ) ≤ B)
    (u : Fin q → ℤ) (hu : ∀ p, 0 < u p) (hinj : Function.Injective u) :
    (q : ℤ) * (q + 1) * (3 * B - 2 * q + 2) ≤
      6 * ∑ p : Fin q, u p * (B - (p.val : ℤ)) := by
  classical
  let a : ℕ → ℤ := fun p => if hp : p < q then u ⟨p, hp⟩ else 0
  have ha_pos : ∀ p, p < q → 0 < a p := by
    intro p hp
    simp [a, hp, hu]
  have ha_inj : ∀ ⦃p r⦄, p < q → r < q → a p = a r → p = r := by
    intro p r hp hr h
    simp only [a, dite_eq_left hp, dite_eq_left hr] at h
    exact congrArg Fin.val (hinj h)
  have hprefix : ∀ n, n ≤ q →
      (n : ℤ) * ((n : ℤ) + 1) ≤
        2 * ∑ p ∈ Finset.range n, a p := by
    intro n hn
    have hae : Function.Injective (fun p : Fin n => a p.val) := by
      intro p r h
      exact Fin.val_injective (ha_inj (lt_of_lt_of_le p.isLt hn)
        (lt_of_lt_of_le r.isLt hn) h)
    have htri := two_mul_triangular_le_sum (fun p : Fin n => a p.val)
      (fun p => ha_pos p.val (lt_of_lt_of_le p.isLt hn)) hae
    simpa [Fin.sum_univ_eq_sum_range] using htri
  have hprefsum :
      ∑ k ∈ Finset.range q,
          ((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) + 1) ≤
        2 * ∑ k ∈ Finset.range q, ∑ p ∈ Finset.range (k + 1), a p := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    exact hprefix (k + 1) (by
      have hk' := Finset.mem_range.mp hk
      omega)
  have hclosed := three_mul_sum_successive_products q
  have hfull := hprefix q le_rfl
  have hnonneg : 0 ≤ B - (q : ℤ) := sub_nonneg.mpr hB
  have hweighted := mul_le_mul_of_nonneg_left hfull hnonneg
  have hconvert :
      (∑ p : Fin q, u p * (B - (p.val : ℤ))) =
        ∑ p ∈ Finset.range q, a p * (B - (p : ℤ)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro p hp
    simp [a, p.isLt]
  rw [hconvert, weighted_prefix_identity]
  nlinarith [hprefsum, hclosed]

end Candidates.A400000GreedyVisibility
