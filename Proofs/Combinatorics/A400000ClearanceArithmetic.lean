module

public import Mathlib.Analysis.SpecificLimits.Basic

/-! Integer gaps and growth for the depth-dependent ternary clearance family. -/

@[expose] public section
set_option autoImplicit false

namespace Candidates.A400000ClearanceCounterfamily

/-- Reverse cumulative gap recurrence. This is not a greedy trajectory. -/
def tail : ℕ → ℕ
  | 0 => 0
  | n + 1 => tail n + 2 * tail n / 3 + 1

def gap (n : ℕ) : ℕ := 2 * tail n / 3 + 1

theorem tail_step (n : ℕ) : tail (n+1) = tail n + gap n := by
  simp [tail, gap, Nat.add_assoc]

theorem gap_pos (n : ℕ) : 0 < gap n := by simp [gap]

theorem tail_strictMono : StrictMono tail := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [tail_step]
  have := gap_pos n
  omega

theorem gap_mono : Monotone gap := by
  intro a b hab
  unfold gap
  exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.mul_le_mul_left 2
    (tail_strictMono.monotone hab))) 1

theorem tail_lt_gap (n : ℕ) : 2 * tail n < 3 * gap n := by
  have := Nat.mod_lt (2 * tail n) (by omega : 0 < 3)
  have := Nat.mod_add_div (2 * tail n) 3
  unfold gap
  omega

/-- Heights are in integers to avoid truncating the defining subtraction. -/
def height (k r : ℕ) : ℤ := 2 * (tail (k-1) : ℤ) + 1 - (tail (k-r) : ℤ)

theorem height_top (k : ℕ) : height k k = 2 * (tail (k-1) : ℤ) + 1 := by
  simp [height, tail]

theorem height_pos (k r : ℕ) (hr : 1 ≤ r) : 0 < height k r := by
  have ht := tail_strictMono.monotone (show k-r ≤ k-1 by omega)
  have ht' : (tail (k-r) : ℤ) ≤ tail (k-1) := by exact_mod_cast ht
  have hn : (0 : ℤ) ≤ tail (k-1) := by positivity
  unfold height
  omega

theorem height_le_top (k r : ℕ) : height k r ≤ height k k := by
  rw [height_top]
  unfold height
  have : (0 : ℤ) ≤ tail (k-r) := by positivity
  omega

theorem height_gap (k r : ℕ) (hr : 1 ≤ r) (hrk : r ≤ k) :
    height k r - height k (r-1) = (gap (k-r) : ℤ) := by
  have he : k - (r-1) = (k-r)+1 := by omega
  simp only [height, he, tail_step, Nat.cast_add]
  ring

theorem height_gap_pos (k r : ℕ) (hr : 1 ≤ r) (hrk : r ≤ k) :
    1 ≤ height k r - height k (r-1) := by
  rw [height_gap k r hr hrk]
  exact_mod_cast gap_pos (k-r)

theorem height_gap_antitone (k r s : ℕ) (hr : 1 ≤ r) (hrs : r ≤ s)
    (hsk : s ≤ k) :
    height k s - height k (s-1) ≤ height k r - height k (r-1) := by
  rw [height_gap k r hr (by omega), height_gap k s (by omega) hsk]
  exact_mod_cast gap_mono (show k-s ≤ k-r by omega)

theorem height_tail_bound (k r : ℕ) (hr : 1 ≤ r) (hrk : r ≤ k) :
    2 * (height k k - height k r) < 3 * (height k r - height k (r-1)) := by
  rw [height_gap k r hr hrk, height_top]
  have ht : 2 * (tail (k-r) : ℤ) < 3 * (gap (k-r) : ℤ) := by
    exact_mod_cast tail_lt_gap (k-r)
  unfold height
  linarith

/-- The rational exponential bound retains the exact rate 5/3. -/
theorem tail_growth (n : ℕ) :
    (tail n : ℚ) ≤ (3/2 : ℚ) * ((5/3 : ℚ)^n - 1) := by
  induction n with
  | zero => simp [tail]
  | succ n ih =>
    have hd := Nat.div_mul_le_self (2 * tail n) 3
    have hdq : (2 * tail n / 3 : ℕ) * (3 : ℚ) ≤ 2 * (tail n : ℚ) := by
      exact_mod_cast hd
    simp only [tail, Nat.cast_add, pow_succ]
    nlinarith

theorem maximum_growth (n : ℕ) :
    (2 * tail n + 1 : ℕ) ≤ (3 : ℚ) * (5/3 : ℚ)^n - 2 := by
  have := tail_growth n
  push_cast
  linarith

theorem length_dominates_square (C : ℕ) :
    ∃ n : ℕ, C * (2 * tail n + 1)^2 < 3^(n+1)-1 := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((9/2 : ℚ) * (C+1))
    (by norm_num : (1 : ℚ) < 27/25)
  refine ⟨n, ?_⟩
  have hb : (0 : ℚ) < (5/3 : ℚ)^n := by positivity
  have hid : (27/25 : ℚ)^n * ((5/3 : ℚ)^n)^2 = (3 : ℚ)^n := by
    calc
      _ = ((27/25 : ℚ) * (5/3 : ℚ)^2)^n := by
        rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm n 2]
      _ = _ := by norm_num
  have hm := maximum_growth n
  have hm0 : (0 : ℚ) ≤ (2 * tail n + 1 : ℕ) := by positivity
  have hm2 : ((2 * tail n + 1 : ℕ) : ℚ)^2 ≤ 9 * ((5/3 : ℚ)^n)^2 := by
    nlinarith
  have hmul := mul_lt_mul_of_pos_right hn (sq_pos_of_pos hb)
  rw [hid] at hmul
  have hC : (0 : ℚ) ≤ C := by positivity
  have hcm := mul_le_mul_of_nonneg_left hm2 hC
  have hp : (1 : ℚ) ≤ (3 : ℚ)^n := one_le_pow₀ (by norm_num)
  have hres : (C : ℚ) * ((2 * tail n + 1 : ℕ) : ℚ)^2 <
      (3 : ℚ)^(n+1) - 1 := by
    rw [pow_succ (3 : ℚ) n]
    nlinarith
  have hpN : 1 ≤ 3^(n+1) := Nat.one_le_pow _ _ (by omega)
  exact_mod_cast hres

end Candidates.A400000ClearanceCounterfamily
