module

public import Combinatorics.A400000ClearanceArithmetic
public import Combinatorics.A400000ClearanceGeometry

/-!
# Full-clearance words with no uniform quadratic length bound

These are depth-dependent positive integer words, not prefixes of the canonical
A400000 sequence and not a claim about historical self-counting. Visibility is
weak: its antecedent includes every intermediate determinant, including ties.
The conclusion supplies clearance in both orientations at once.
-/

@[expose] public section

set_option autoImplicit false

namespace Candidates.A400000ClearanceCounterfamily

open Candidates.A400000ClearanceGeometry

/-- Zero-based determinant in a finite integer word. The row at `(i,t,j)` is
`(j-t, -(j-i), t-i)`, with every subtraction performed in integers. -/
def determinant (w : List ℤ) (i t j : ℕ) : ℤ :=
  ((j : ℤ) - t) * w.getD i 0 - ((j : ℤ) - i) * w.getD t 0 +
    ((t : ℤ) - i) * w.getD j 0

/-- FULL clearance, for all weakly visible endpoint pairs in the finite word. -/
def FullWord (w : List ℤ) : Prop :=
  ∀ i j, i < j → j < w.length →
    (∀ t, i < t → t < j → 0 ≤ determinant w i t j) →
    ∀ t, i < t → t < j →
      max ((t : ℤ) - i) ((j : ℤ) - t) ≤ determinant w i t j

/-- Every child uses the levels of the final depth, not levels from an earlier
member of the family. -/
def family (k : ℕ) : List ℤ := word (height k) k

/-- The exact maximum height at positive depth. -/
def maximum (k : ℕ) : ℕ := 2 * tail (k-1) + 1

private theorem mem_word_level (h : ℕ → ℤ) (k : ℕ) (x : ℤ)
    (hx : x ∈ word h k) : ∃ r, 1 ≤ r ∧ r ≤ k ∧ x = h r := by
  induction k with
  | zero => simp [word] at hx
  | succ k ih =>
    have child : x ∈ word h k → ∃ r, 1 ≤ r ∧ r ≤ k+1 ∧ x = h r := by
      intro hm
      obtain ⟨r, hr, hrk, he⟩ := ih hm
      exact ⟨r, hr, by omega, he⟩
    simp only [word, List.mem_append, List.mem_singleton] at hx
    rcases hx with (((hx | hx) | hx) | hx) | hx
    · exact child hx
    · exact ⟨k+1, by omega, le_rfl, hx⟩
    · exact child hx
    · exact ⟨k+1, by omega, le_rfl, hx⟩
    · exact child hx

theorem family_length (k : ℕ) : (family k).length = 3^k - 1 := by
  have := word_length (height k) k
  unfold family
  omega

theorem family_positive_bounded (k : ℕ) :
    ∀ x ∈ family k, 0 < x ∧ x ≤ (maximum k : ℤ) := by
  intro x hx
  obtain ⟨r, hr, _, rfl⟩ := mem_word_level (height k) k x hx
  refine ⟨height_pos k r hr, ?_⟩
  have := height_le_top k r
  simpa [height_top, maximum] using this

theorem maximum_pos (k : ℕ) : 0 < maximum k := by
  simp [maximum]

theorem maximum_mem_family (k : ℕ) (hk : 1 ≤ k) :
    (maximum k : ℤ) ∈ family k := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n+1 := ⟨k-1, by omega⟩
  have ht : (maximum (n+1) : ℤ) = height (n+1) (n+1) := by
    simp [maximum, height_top]
  rw [ht]
  simp [family, word]

private theorem word_determinant (h : ℕ → ℤ) (k i t j : ℕ)
    (hi : i < (word h k).length) (ht : t < (word h k).length)
    (hj : j < (word h k).length) :
    clearance (profile h k) ((i : ℤ)+1) ((t : ℤ)+1) ((j : ℤ)+1) =
      determinant (word h k) i t j := by
  unfold clearance
  rw [← word_getD h k i hi, ← word_getD h k t ht, ← word_getD h k j hj]
  unfold determinant
  ring

/-- The profile theorem concerns exactly the entries of the finite list,
with no restriction or weakening of its weak visibility antecedent. -/
theorem fullWord_of_profile (h : ℕ → ℤ) (k : ℕ)
    (hf : Full ((3 : ℤ)^k) (profile h k)) : FullWord (word h k) := by
  intro i j hij hj hv t hit htj
  have hi : i < (word h k).length := by omega
  have ht : t < (word h k).length := by omega
  have hlen : ((word h k).length : ℤ)+1 = (3 : ℤ)^k := by
    exact_mod_cast word_length h k
  have hvis : ∀ u : ℤ, (i : ℤ)+1 < u → u < (j : ℤ)+1 →
      0 ≤ clearance (profile h k) ((i : ℤ)+1) u ((j : ℤ)+1) := by
    intro u hiu huj
    let v : ℕ := (u-1).toNat
    have he : (v : ℤ)+1 = u := by
      dsimp [v]
      rw [Int.toNat_of_nonneg (by omega)]
      omega
    have hiv : i < v := by omega
    have hvj : v < j := by omega
    rw [← he, word_determinant h k i v j hi (by omega) hj]
    exact hv v hiv hvj
  have hc := hf ((i : ℤ)+1) ((j : ℤ)+1) (by omega) (by omega)
    (by omega) hvis ((t : ℤ)+1) (by omega) (by omega)
  rw [word_determinant h k i t j hi ht hj] at hc
  simpa only [add_sub_add_right_eq_sub] using hc

theorem family_full (k : ℕ) : FullWord (family k) := by
  apply fullWord_of_profile
  apply profile_full (height k) k
  · intro r hr hrk
    exact height_gap_pos k r (by omega) hrk
  · intro r hr hrk
    simpa using height_gap_antitone k r (r+1) (by omega) (by omega) (by omega)
  · intro r hr hrk
    exact height_tail_bound k r (by omega) (by omega)

theorem family_length_dominates_square (C : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ C * (maximum k)^2 < (family k).length := by
  obtain ⟨n, hn⟩ := length_dominates_square C
  refine ⟨n+1, by omega, ?_⟩
  simpa [maximum, family_length] using hn

/-- Normalized lengths are unbounded with respect to the exact attained
maximum, not merely a convenient height parameter. -/
theorem family_ratio_unbounded (C : ℝ) :
    ∃ k : ℕ, 1 ≤ k ∧ C < ((family k).length : ℝ) / (maximum k : ℝ)^2 := by
  obtain ⟨N, hN⟩ := exists_nat_gt C
  obtain ⟨k, hk, hlt⟩ := family_length_dominates_square N
  refine ⟨k, hk, ?_⟩
  have hm : (0 : ℝ) < maximum k := by exact_mod_cast maximum_pos k
  have hltR : (N : ℝ) * (maximum k : ℝ)^2 < ((family k).length : ℝ) := by
    exact_mod_cast hlt
  apply (lt_div_iff₀ (sq_pos_of_pos hm)).2
  exact (mul_lt_mul_of_pos_right hN (sq_pos_of_pos hm)).trans hltR

/-- A natural maximum is positive, attained, and bounds every positive integer
entry. Keeping attainment explicit rules out a proxy height statistic. -/
def PositiveWithMaximum (w : List ℤ) (M : ℕ) : Prop :=
  0 < M ∧ (∀ x ∈ w, 0 < x ∧ x ≤ (M : ℤ)) ∧ (M : ℤ) ∈ w

theorem family_maximum (k : ℕ) (hk : 1 ≤ k) :
    PositiveWithMaximum (family k) (maximum k) :=
  ⟨maximum_pos k, family_positive_bounded k, maximum_mem_family k hk⟩

/-- Genuine full-clearance positive integer words have unbounded normalized
length. This statement has no canonical or historical self-counting premise. -/
theorem counterfamily (C : ℝ) :
    ∃ (w : List ℤ) (M : ℕ), PositiveWithMaximum w M ∧ FullWord w ∧
      C * (M : ℝ)^2 < (w.length : ℝ) := by
  obtain ⟨k, hk, hratio⟩ := family_ratio_unbounded C
  refine ⟨family k, maximum k, family_maximum k hk, family_full k, ?_⟩
  have hm : (0 : ℝ) < maximum k := by exact_mod_cast maximum_pos k
  exact (lt_div_iff₀ (sq_pos_of_pos hm)).1 hratio

theorem no_uniform_quadratic_bound :
    ¬ ∃ C : ℝ, ∀ (w : List ℤ) (M : ℕ),
      PositiveWithMaximum w M → FullWord w →
        (w.length : ℝ) ≤ C * (M : ℝ)^2 := by
  rintro ⟨C, hC⟩
  obtain ⟨w, M, hp, hf, hlt⟩ := counterfamily C
  exact (not_lt_of_ge (hC w M hp hf)) hlt

/-- In particular no nonnegative constant gives a uniform power bound at any
real exponent at most two. FULL alone is insufficient even at exponent two. -/
theorem no_uniform_subquadratic_bound (p : ℝ) (hp : p ≤ 2) :
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : List ℤ) (M : ℕ),
      PositiveWithMaximum w M → FullWord w →
        (w.length : ℝ) ≤ C * (M : ℝ)^p := by
  rintro ⟨C, hC, hb⟩
  obtain ⟨w, M, hmax, hf, hlt⟩ := counterfamily C
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast hmax.1
  have hpow : (M : ℝ)^p ≤ (M : ℝ)^2 := by
    simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le hm hp
  have hb' := (hb w M hmax hf).trans (mul_le_mul_of_nonneg_left hpow hC)
  exact (not_lt_of_ge hb') hlt

end Candidates.A400000ClearanceCounterfamily
