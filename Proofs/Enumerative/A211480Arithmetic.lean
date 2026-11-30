module

public import Enumerative.A211480Lattice

/-! Exact residue arithmetic for the actual finite three-coin count, valid for n ≥ 1. -/

public section

set_option autoImplicit false

namespace Enumerative.A211480Arithmetic

open Enumerative.A211480Lattice

/-- The three shifted coin counts partition the residue formula at every
positive index. -/
theorem coinCount_identity (n : ℕ) (hn : 1 ≤ n) :
    coinCount (6 * n + 1) =
      coinCount (4 * n - 1) + coinCount (4 * n) + coinCount (2 * n - 1) := by
  obtain ⟨q, s, hs, rfl⟩ : ∃ q s : ℕ, s < 3 ∧ n = 3 * q + s := by
    refine ⟨n / 3, n % 3, Nat.mod_lt _ (by norm_num), ?_⟩
    have hdiv := Nat.mod_add_div n 3
    omega
  interval_cases s
  · simp only [add_zero] at hn ⊢
    have hq : 1 ≤ q := by omega
    obtain ⟨p, rfl⟩ : ∃ p : ℕ, q = p + 1 := ⟨q - 1, by omega⟩
    have h₁ : 4 * (3 * (p + 1)) - 1 = 6 * (2 * p + 1) + 5 := by omega
    have h₂ : 4 * (3 * (p + 1)) = 6 * (2 * p + 2) + 0 := by omega
    have h₃ : 2 * (3 * (p + 1)) - 1 = 6 * p + 5 := by omega
    rw [h₁, h₂, h₃]
    rw [coinCount_residue (3 * (p + 1)) 1 (by norm_num),
      coinCount_residue (2 * p + 1) 5 (by norm_num),
      coinCount_residue (2 * p + 2) 0 (by norm_num),
      coinCount_residue p 5 (by norm_num)]
    norm_num
    ring
  · have h₁ : 4 * (3 * q + 1) - 1 = 6 * (2 * q) + 3 := by omega
    have h₂ : 4 * (3 * q + 1) = 6 * (2 * q) + 4 := by omega
    have h₃ : 2 * (3 * q + 1) - 1 = 6 * q + 1 := by omega
    rw [h₁, h₂, h₃]
    rw [coinCount_residue (3 * q + 1) 1 (by norm_num),
      coinCount_residue (2 * q) 3 (by norm_num),
      coinCount_residue (2 * q) 4 (by norm_num),
      coinCount_residue q 1 (by norm_num)]
    norm_num
    ring
  · have h₁ : 4 * (3 * q + 2) - 1 = 6 * (2 * q + 1) + 1 := by omega
    have h₂ : 4 * (3 * q + 2) = 6 * (2 * q + 1) + 2 := by omega
    have h₃ : 2 * (3 * q + 2) - 1 = 6 * q + 3 := by omega
    rw [h₁, h₂, h₃]
    rw [coinCount_residue (3 * q + 2) 1 (by norm_num),
      coinCount_residue (2 * q + 1) 1 (by norm_num),
      coinCount_residue (2 * q + 1) 2 (by norm_num),
      coinCount_residue q 3 (by norm_num)]
    norm_num
    ring

end Enumerative.A211480Arithmetic
