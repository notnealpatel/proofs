module

public import Combinatorics.A400000RecordResetLength
public import Combinatorics.A400000PartialSumBound

/-!
# Sublinear replay mass at guaranteed reset lengths

The partial-sum square bound gives a cubic square bound for replay mass.
Combining this with the quadratic guaranteed-length bound gives a quartic
estimate in height, and hence an unconditional sublinear aggregate on records.
-/

@[expose] public section

set_option autoImplicit false

namespace Candidates.A400000Research

open Candidates.A400000GreedyVisibility Filter
open scoped Topology BigOperators

noncomputable section

/-- Replay mass of the first `L` zero-indexed terms, including unit costs. -/
def spikeReplayMass (L : ℕ) : ℕ := ∑ i ∈ Finset.range L, (term i + 1)

/-- The unit replay costs contribute exactly the length. -/
theorem spikeReplayMass_eq_sum_add (L : ℕ) :
    spikeReplayMass L = (∑ i ∈ Finset.range L, term i) + L := by
  simp [spikeReplayMass, Finset.sum_add_distrib]

@[simp] theorem spikeReplayMass_zero : spikeReplayMass 0 = 0 := by
  simp [spikeReplayMass]

/-- Positive lengths satisfy the replay-mass square bound. The additional
`2 * L^2` from the unit costs is absorbed by `2 * L^3`. -/
theorem spikeReplayMass_sq_le (L : ℕ) (hL : 1 ≤ L) :
    spikeReplayMass L ^ 2 ≤ 1154 * L ^ 3 := by
  have hp := term_partialSum_sq_le L
  have hlen : L ^ 2 ≤ L ^ 3 := by
    calc
      L ^ 2 = L ^ 2 * 1 := by ring
      _ ≤ L ^ 2 * L := Nat.mul_le_mul_left _ hL
      _ = L ^ 3 := by ring
  rw [spikeReplayMass_eq_sum_add]
  calc
    _ ≤ 2 * ((∑ i ∈ Finset.range L, term i) ^ 2 + L ^ 2) := add_sq_le
    _ ≤ 2 * (576 * L ^ 3 + L ^ 3) :=
      Nat.mul_le_mul_left 2 (Nat.add_le_add hp hlen)
    _ = 1154 * L ^ 3 := by ring

/-- At positive heights the guaranteed length has square at most twice height.
The case of length at most one is separate because subtraction is natural. -/
theorem spikeGuaranteedLength_sq_le (H : ℕ) (hH : 1 ≤ H) :
    spikeGuaranteedLength H ^ 2 ≤ 2 * H := by
  have hb := spikeGuaranteedLength_mul_pred_le H
  by_cases hk : spikeGuaranteedLength H ≤ 1
  · have hsq : spikeGuaranteedLength H ^ 2 ≤ 1 := by
      simpa [pow_two] using Nat.mul_le_mul hk hk
    omega
  · have hpred : spikeGuaranteedLength H - 1 + 1 = spikeGuaranteedLength H := by
      omega
    have hdouble : spikeGuaranteedLength H ≤ 2 * (spikeGuaranteedLength H - 1) := by
      omega
    calc
      spikeGuaranteedLength H ^ 2 = spikeGuaranteedLength H * spikeGuaranteedLength H :=
        pow_two _
      _ ≤ spikeGuaranteedLength H * (2 * (spikeGuaranteedLength H - 1)) :=
        Nat.mul_le_mul_left _ hdouble
      _ = 2 * (spikeGuaranteedLength H * (spikeGuaranteedLength H - 1)) := by ring
      _ ≤ 2 * H := Nat.mul_le_mul_left 2 hb

/-- Replay mass at the guaranteed length has fourth power bounded cubically
in the positive height. No claim is needed at zero, where `K(0) = 1`. -/
theorem spikeReplayMass_guaranteedLength_fourth_le (H : ℕ) (hH : 1 ≤ H) :
    spikeReplayMass (spikeGuaranteedLength H) ^ 4 ≤ 8 * 1154 ^ 2 * H ^ 3 := by
  have hKpos : 1 ≤ spikeGuaranteedLength H :=
    le_spikeGuaranteedLength H 1 (by simp)
  have hR := spikeReplayMass_sq_le (spikeGuaranteedLength H) hKpos
  have hK := spikeGuaranteedLength_sq_le H hH
  calc
    _ = (spikeReplayMass (spikeGuaranteedLength H) ^ 2) ^ 2 := by ring
    _ ≤ (1154 * spikeGuaranteedLength H ^ 3) ^ 2 :=
      pow_le_pow_left₀ (Nat.zero_le _) hR 2
    _ = 1154 ^ 2 * (spikeGuaranteedLength H ^ 2) ^ 3 := by ring
    _ ≤ 1154 ^ 2 * (2 * H) ^ 3 :=
      Nat.mul_le_mul_left _ (pow_le_pow_left₀ (Nat.zero_le _) hK 3)
    _ = 8 * 1154 ^ 2 * H ^ 3 := by ring

/-- A quartic bound with cubic growth implies a sublinear ratio, using only
integer powers and an explicit polynomial epsilon estimate. -/
theorem div_tendsto_zero_of_fourth_le_cube (f : ℕ → ℕ) (C : ℕ)
    (hf : ∀ H : ℕ, 1 ≤ H → f H ^ 4 ≤ C * H ^ 3) :
    Tendsto (fun H : ℕ => (f H : ℝ) / (H : ℝ)) atTop (nhds 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N : ℕ, hN⟩ := exists_nat_gt ((C : ℝ) / ε ^ 4)
  refine ⟨max N 1, ?_⟩
  intro H hH
  have hHnat : 1 ≤ H := le_trans (le_max_right _ _) hH
  have hHpos : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hNH : (N : ℝ) ≤ H := by exact_mod_cast (show N ≤ H by omega)
  have hcoef : (C : ℝ) < ε ^ 4 * (H : ℝ) := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < ε ^ 4)).mp (hN.trans_le hNH)
    simpa [mul_comm] using this
  have hb : (f H : ℝ) ^ 4 ≤ (C : ℝ) * (H : ℝ) ^ 3 := by
    exact_mod_cast hf H hHnat
  have hpow : (f H : ℝ) ^ 4 < (ε * (H : ℝ)) ^ 4 := by
    calc
      _ ≤ (C : ℝ) * (H : ℝ) ^ 3 := hb
      _ < (ε ^ 4 * (H : ℝ)) * (H : ℝ) ^ 3 :=
        mul_lt_mul_of_pos_right hcoef (by positivity)
      _ = _ := by ring
  have hratio : (f H : ℝ) / (H : ℝ) < ε := by
    apply (div_lt_iff₀ hHpos).mpr
    exact lt_of_pow_lt_pow_left₀ 4 (by positivity) hpow
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact hratio

/-- Unconditional sublinear replay mass at a guaranteed reset length. -/
theorem spikeReplayMass_guaranteedLength_div_tendsto_zero :
    Tendsto
      (fun H : ℕ => (spikeReplayMass (spikeGuaranteedLength H) : ℝ) / (H : ℝ))
      atTop (nhds 0) :=
  div_tendsto_zero_of_fourth_le_cube
    (fun H => spikeReplayMass (spikeGuaranteedLength H)) (8 * 1154 ^ 2)
    spikeReplayMass_guaranteedLength_fourth_le

/-- The total guaranteed replay mass on strict records is unconditionally
`o(N)`. This is a mass statement, not an identification of actual replay windows. -/
theorem spikeReplayMass_sum_div_tendsto_zero :
    Tendsto
      (fun N =>
        ((∑ r ∈ spikeRecords N, spikeReplayMass (spikeGuaranteedLength (term r)) : ℕ) : ℝ) /
          (N : ℝ)) atTop (nhds 0) :=
  spikeRecords_weight_sum_div_tendsto_zero
    (fun H => spikeReplayMass (spikeGuaranteedLength H))
    spikeReplayMass_guaranteedLength_div_tendsto_zero

end
end Candidates.A400000Research
