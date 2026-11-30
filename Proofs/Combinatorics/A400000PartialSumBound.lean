module

public import Combinatorics.A400000RankCounting

public section

set_option autoImplicit false

namespace Candidates.A400000GreedyVisibility
open scoped BigOperators

private theorem inverse_cube_step (n : ℕ) (hn : 1 ≤ n) :
    (1 : ℝ) / ((n+1 : ℕ) : ℝ)^3 ≤
      1 / (2*(n:ℝ)^2) - 1 / (2*((n+1 : ℕ):ℝ)^2) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  push_cast
  field_simp
  nlinarith

private theorem inverse_cube_tail (b N : ℕ) (hb : 1 ≤ b) :
    (∑ B ∈ Finset.Ico (b+1) (N+1), (1:ℝ)/(B:ℝ)^3) ≤ 1/(2*(b:ℝ)^2) := by
  by_cases h : N ≤ b
  · simp [Finset.Ico_eq_empty_of_le (by omega : N+1 ≤ b+1)]
  have haux : ∀ n, b ≤ n →
      (∑ B ∈ Finset.Ico (b+1) (n+1), (1:ℝ)/(B:ℝ)^3) ≤
        1/(2*(b:ℝ)^2) - 1/(2*(n:ℝ)^2) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [Finset.sum_Ico_succ_top (by omega : b+1 ≤ n+1)]
      have hs := inverse_cube_step n (by omega)
      linarith
  have := haux N (by omega)
  have : (0:ℝ) ≤ 1/(2*(N:ℝ)^2) := by positivity
  linarith [haux N (by omega)]

private theorem layer_sum_bound (N b : ℕ) :
    (∑ t ∈ Finset.range N, (term t : ℝ)) ≤ (N:ℝ)*b +
      ∑ B ∈ Finset.Ico (b+1) (N+1),
        (((Finset.range N).filter (fun t => B ≤ term t)).card : ℝ) := by
  classical
  have hx (x : ℕ) (hx : x ≤ N) :
      (x:ℝ) ≤ b + ∑ B ∈ Finset.Ico (b+1) (N+1), (if B ≤ x then (1:ℝ) else 0) := by
    rw [← Finset.sum_filter]
    have heq : ((Finset.Ico (b+1) (N+1)).filter (fun B => B ≤ x)) =
        Finset.Ico (b+1) (x+1) := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_Ico]
      omega
    rw [heq]
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    exact_mod_cast (show x ≤ b + (x+1-(b+1)) by omega)
  calc
    _ ≤ ∑ t ∈ Finset.range N, ((b:ℝ) +
        ∑ B ∈ Finset.Ico (b+1) (N+1), (if B ≤ term t then (1:ℝ) else 0)) := by
      apply Finset.sum_le_sum
      intro t ht
      exact hx _ ((term_le_index t).trans (Finset.mem_range.mp ht).le)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      simp

/-- Layer counting plus the finite reciprocal-cube tail. -/
theorem term_partialSum_layer_bound (N b : ℕ) (hb : 1 ≤ b) :
    (∑ t ∈ Finset.range N, (term t : ℝ)) ≤
      (N:ℝ)*b + N + 4*(N:ℝ)^2/b +
        64*N*(∑ t ∈ Finset.range N, (term t : ℝ))/(9*(b:ℝ)^2) := by
  classical
  let P : ℝ := ∑ t ∈ Finset.range N, (term t : ℝ)
  let S := Finset.Ico (b+1) (N+1)
  have hp : 0 ≤ P := by dsimp [P]; positivity
  have hbr : (0:ℝ) < b := by exact_mod_cast hb
  have hcard : (S.card:ℝ) ≤ N := by
    dsimp [S]
    simp only [Nat.card_Ico]
    exact_mod_cast (show N+1-(b+1) ≤ N by omega)
  have hc : (∑ B ∈ S, (((Finset.range N).filter (fun t => B ≤ term t)).card:ℝ)) ≤
      ∑ B ∈ S, (1 + 4*(N:ℝ)/(b:ℝ) + (128*(N:ℝ)*P/9) * (1/(B:ℝ)^3)) := by
    apply Finset.sum_le_sum
    intro B hB
    have hBb : b ≤ B := by have := (Finset.mem_Ico.mp hB).1; omega
    have hBR : (b:ℝ) ≤ B := by exact_mod_cast hBb
    have hcount := term_threshold_count_bound B N (by omega)
    have hdiv : 4*(N:ℝ)/(B:ℝ) ≤ 4*(N:ℝ)/(b:ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hbr hBR
    have heq : 128*(N:ℝ)*(∑ t ∈ Finset.range N, term t : ℕ)/(9*(B:ℝ)^3) =
        (128*(N:ℝ)*P/9)*(1/(B:ℝ)^3) := by
      dsimp [P]
      push_cast
      ring
    rw [heq] at hcount
    linarith
  have ht : (∑ B ∈ S, (1:ℝ)/(B:ℝ)^3) ≤ 1/(2*(b:ℝ)^2) :=
    inverse_cube_tail b N hb
  have hc' : (∑ B ∈ S, (((Finset.range N).filter (fun t => B ≤ term t)).card:ℝ)) ≤
      (N:ℝ)*(1+4*(N:ℝ)/b) + (128*(N:ℝ)*P/9)*(1/(2*(b:ℝ)^2)) := by
    calc
      _ ≤ _ := hc
      _ = (S.card:ℝ)*(1+4*(N:ℝ)/b) +
          (128*(N:ℝ)*P/9)*(∑ B ∈ S, (1:ℝ)/(B:ℝ)^3) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_right hcard (by positivity))
        (mul_le_mul_of_nonneg_left ht (by positivity))
  have hl := layer_sum_bound N b
  change P ≤ (N:ℝ)*b + _ at hl
  change P ≤ _
  have heq : (N:ℝ)*(1+4*(N:ℝ)/b) + (128*(N:ℝ)*P/9)*(1/(2*(b:ℝ)^2)) =
      N + 4*(N:ℝ)^2/b + 64*N*P/(9*(b:ℝ)^2) := by ring
  rw [heq] at hc'
  dsimp [S] at hc'
  linarith

/-- A global subquadratic prefix bound; no isolated-maximum cubic claim is used. -/
theorem term_partialSum_sq_le (N : ℕ) :
    (∑ t ∈ Finset.range N, term t)^2 ≤ 576*N^3 := by
  by_cases hN : N = 0
  · subst N; simp
  have hNpos : 1 ≤ N := by omega
  let s := Nat.sqrt N
  let u : ℝ := (s:ℝ)+1
  let P : ℝ := ∑ t ∈ Finset.range N, (term t:ℝ)
  have hp : 0 ≤ P := by dsimp [P]; positivity
  have hu : 1 ≤ u := by dsimp [u]; have := Nat.cast_nonneg (α := ℝ) s; linarith
  have hupper : (N:ℝ) < u^2 := by
    dsimp [u, s]
    exact_mod_cast Nat.lt_succ_sqrt' N
  have hlower : (s:ℝ)^2 ≤ N := by exact_mod_cast Nat.sqrt_le' N
  have hspos : 1 ≤ s := (Nat.sqrt_pos.mpr (by omega : 0 < N))
  have huN : u^2 ≤ 4*(N:ℝ) := by
    have hsR : (1:ℝ) ≤ s := by exact_mod_cast hspos
    dsimp [u]
    nlinarith
  have hbound := term_partialSum_layer_bound N (4*(s+1)) (by omega)
  have hbcast : ((4*(s+1):ℕ):ℝ) = 4*u := by dsimp [u]; push_cast; ring
  rw [hbcast] at hbound
  change P ≤ _ at hbound
  have hlin : 4*(N:ℝ)^2/(4*u) ≤ (N:ℝ)*u := by
    apply (div_le_iff₀ (by positivity : (0:ℝ)<4*u)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hupper.le (show (0:ℝ) ≤ N by positivity)]
  have hcoef : 64*(N:ℝ)*P/(9*(4*u)^2) ≤ (4/9:ℝ)*P := by
    apply (div_le_iff₀ (by positivity : (0:ℝ)<9*(4*u)^2)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hupper.le hp]
  have hPN : P ≤ 12*(N:ℝ)*u := by
    have hNu : (N:ℝ) ≤ (N:ℝ)*u := by nlinarith
    nlinarith
  have hsquare : P^2 ≤ 576*(N:ℝ)^3 := by
    have hh := mul_self_le_mul_self hp hPN
    have hmul := mul_le_mul_of_nonneg_left huN (show (0:ℝ) ≤ 144*(N:ℝ)^2 by positivity)
    nlinarith
  dsimp [P] at hsquare
  exact_mod_cast hsquare

end Candidates.A400000GreedyVisibility
