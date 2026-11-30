/-
Threshold counting from the rank-window cost. Prefix costs in the public
statements are literal natural sums, coerced to the reals. No positivity of
the prefix cost is needed.
-/
module

public import Combinatorics.A400000RankWindowCost

public section

set_option autoImplicit false

namespace Candidates.A400000GreedyVisibility

/-- Two high terms a short distance apart force a cubic prefix cost. -/
theorem term_pair_threshold_cost (B i j N : ℕ) (hB : 1 ≤ B)
    (hij : i < j) (hjN : j < N) (hi : B ≤ term i) (hj : B ≤ term j)
    (hshort : 4 * (j - i) ≤ B) :
    9 * (B : ℝ) ^ 3 ≤
      128 * ((j - i : ℕ) : ℝ) * ((∑ t ∈ Finset.range N, term t : ℕ) : ℝ) := by
  let d := j - i
  let M := term i
  let ell := min (term j) M - d
  have hdB : 4 * d ≤ B := hshort
  have hmB : B ≤ min (term j) M := Nat.le_min.mpr ⟨hj, hi⟩
  have hdmin : d ≤ min (term j) M := by omega
  have hell : d + ell = min (term j) M := by
    dsimp [ell]
    omega
  have hM : d + ell ≤ M := by omega
  have hfour : 3 * B ≤ 4 * ell := by omega
  have hw := term_rank_window_cost j i hij
  change 6 * (d : ℤ) * (∑ t ∈ Finset.range i, (term t : ℤ)) ≥
    6 * (d : ℤ) * (ell : ℤ) * (M : ℤ) +
      (ell : ℤ) * ((ell : ℤ) + 1) *
        (3 * (M : ℤ) - 3 * (d : ℤ) - 2 * (ell : ℤ) + 2) at hw
  have hwR : 6 * (d : ℝ) * (∑ t ∈ Finset.range i, (term t : ℝ)) ≥
    6 * (d : ℝ) * (ell : ℝ) * (M : ℝ) +
      (ell : ℝ) * ((ell : ℝ) + 1) *
        (3 * (M : ℝ) - 3 * (d : ℝ) - 2 * (ell : ℝ) + 2) := by
    exact_mod_cast hw
  have hMR : (d : ℝ) + ell ≤ M := by exact_mod_cast hM
  have hfourR : 3 * (B : ℝ) ≤ 4 * ell := by exact_mod_cast hfour
  have hbracket : (ell : ℝ) ≤ 3 * M - 3 * d - 2 * ell + 2 := by linarith
  have hcube : (ell : ℝ) ^ 3 ≤ (ell : ℝ) * (ell + 1) *
      (3 * M - 3 * d - 2 * ell + 2) := by
    calc
      (ell : ℝ) ^ 3 ≤ (ell : ℝ) * (ell + 1) * ell := by
        nlinarith [sq_nonneg (ell : ℝ)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hbracket (by positivity)
  have hcost : (ell : ℝ) ^ 3 ≤
      6 * (d : ℝ) * (∑ t ∈ Finset.range i, (term t : ℝ)) := by
    have hnonneg : 0 ≤ 6 * (d : ℝ) * (ell : ℝ) * (M : ℝ) := by positivity
    linarith
  have hsum : (∑ t ∈ Finset.range i, (term t : ℝ)) ≤
      ((∑ t ∈ Finset.range N, term t : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by omega)) (fun _ _ _ => by positivity)
  have hcostN := hcost.trans (mul_le_mul_of_nonneg_left hsum
    (show 0 ≤ 6 * (d : ℝ) by positivity))
  have hcubes := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 3 * B) hfourR 3
  change 9 * (B : ℝ) ^ 3 ≤
    128 * (d : ℝ) * ((∑ t ∈ Finset.range N, term t : ℕ) : ℝ)
  nlinarith only [hcostN, hcubes]

/-- Finite ordered packing with a reciprocal separation parameter. The proof
uses only nonnegativity of `C`, not strict positivity. -/
private theorem card_le_one_add_mul_of_separated (s : Finset ℕ) (N : ℕ) (C : ℝ)
    (hC : 0 ≤ C) (hN : ∀ i ∈ s, i < N)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i < j → 1 ≤ C * ((j : ℝ) - i)) :
    (s.card : ℝ) ≤ 1 + C * N := by
  let f : Fin s.card ↪o ℕ := s.orderEmbOfFin rfl
  have hmem (r : Fin s.card) : f r ∈ s := s.orderEmbOfFin_mem rfl r
  have hrank : ∀ r (hr : r < s.card), (r : ℝ) ≤ C * (f ⟨r, hr⟩ : ℝ) := by
    intro r
    induction r with
    | zero =>
        intro hr
        simp only [Nat.cast_zero]
        exact mul_nonneg hC (Nat.cast_nonneg _)
    | succ r ih =>
        intro hr
        have hr' : r < s.card := by omega
        have hij : f ⟨r, hr'⟩ < f ⟨r + 1, hr⟩ := f.strictMono (by simp)
        have hs := hsep _ (hmem ⟨r, hr'⟩) _ (hmem ⟨r + 1, hr⟩) hij
        have hi := ih hr'
        push_cast
        nlinarith only [hs, hi]
  by_cases hs : s.card = 0
  · simp only [hs, Nat.cast_zero]
    positivity
  have hl : s.card - 1 < s.card := by omega
  have hlast := hrank (s.card - 1) hl
  have hbound : C * (f ⟨s.card - 1, hl⟩ : ℝ) ≤ C * N :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast (hN _ (hmem ⟨s.card - 1, hl⟩)).le) hC
  have hcast : ((s.card - 1 : ℕ) : ℝ) = (s.card : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ s.card)]
    norm_num
  rw [hcast] at hlast
  linarith

/-- A uniform threshold-count bound. In particular, the prefix sum is allowed
to be zero: no step divides by it. All divisions in this statement are real. -/
theorem term_threshold_count_bound (B N : ℕ) (hB : 1 ≤ B) :
    (((Finset.range N).filter (fun t => B ≤ term t)).card : ℝ) ≤
      1 + 4 * (N : ℝ) / B +
        128 * (N : ℝ) * ((∑ t ∈ Finset.range N, term t : ℕ) : ℝ) /
          (9 * (B : ℝ) ^ 3) := by
  classical
  have hBR : 0 < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hden : 0 < 9 * (B : ℝ) ^ 3 := by positivity
  let C : ℝ := 4 / B +
    128 * ((∑ t ∈ Finset.range N, term t : ℕ) : ℝ) / (9 * (B : ℝ) ^ 3)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hsep : ∀ i ∈ (Finset.range N).filter (fun t => B ≤ term t),
      ∀ j ∈ (Finset.range N).filter (fun t => B ≤ term t),
      i < j → 1 ≤ C * ((j : ℝ) - i) := by
    intro i hi j hj hij
    obtain ⟨hiN, hiB⟩ := Finset.mem_filter.mp hi
    obtain ⟨hjN, hjB⟩ := Finset.mem_filter.mp hj
    have hd : ((j - i : ℕ) : ℝ) = (j : ℝ) - i := Nat.cast_sub hij.le
    rw [← hd]
    by_cases hshort : 4 * (j - i) ≤ B
    · have hc := term_pair_threshold_cost B i j N hB hij
        (Finset.mem_range.mp hjN) hiB hjB hshort
      have hfrac : 1 ≤
          (128 * ((j - i : ℕ) : ℝ) * ((∑ t ∈ Finset.range N, term t : ℕ) : ℝ)) /
            (9 * (B : ℝ) ^ 3) := by
        apply (le_div_iff₀ hden).mpr
        simpa only [one_mul] using hc
      have hpos : 0 ≤ 4 / (B : ℝ) * ((j - i : ℕ) : ℝ) := by positivity
      dsimp [C]
      calc
        1 ≤ _ := hfrac
        _ = (128 * ((∑ t ∈ Finset.range N, term t : ℕ) : ℝ) /
            (9 * (B : ℝ) ^ 3)) * ((j - i : ℕ) : ℝ) := by ring
        _ ≤ _ := by nlinarith only [hpos]
    · have hlong : (B : ℝ) < 4 * ((j - i : ℕ) : ℝ) := by
        exact_mod_cast (show B < 4 * (j - i) by omega)
      have hfrac : 1 ≤ 4 / (B : ℝ) * ((j - i : ℕ) : ℝ) := by
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ hBR).mpr
        linarith
      have hpos : 0 ≤
          (128 * ((∑ t ∈ Finset.range N, term t : ℕ) : ℝ) /
            (9 * (B : ℝ) ^ 3)) * ((j - i : ℕ) : ℝ) := by positivity
      dsimp [C]
      nlinarith only [hfrac, hpos]
  have hcount := card_le_one_add_mul_of_separated
    ((Finset.range N).filter (fun t => B ≤ term t)) N C hC
    (fun _ ht => Finset.mem_range.mp (Finset.mem_filter.mp ht).1) hsep
  calc
    _ ≤ 1 + C * N := hcount
    _ = _ := by dsimp [C]; ring

end Candidates.A400000GreedyVisibility
