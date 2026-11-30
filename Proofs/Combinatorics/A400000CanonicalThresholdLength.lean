module

public import Combinatorics.A400000BoundedBlocks
public import Combinatorics.A400000RecordResetLength

/-!
# Canonical threshold lengths

The least one-based `t ≥ 2` with `(t+1)*a t ≥ H` is sublinear in `H`.
Its total over strict records is unconditionally `o(N)`. These are threshold
length statements only: no identification with actual replay windows, first
failure statement, replay mass estimate, or finite-average premise is used.
-/

@[expose] public section

set_option autoImplicit false

namespace Candidates.A400000Research

open Candidates.A400000GreedyVisibility Filter
open scoped Topology BigOperators

noncomputable section

theorem canonicalThreshold_exists (H : ℕ) :
    ∃ t : ℕ, 2 ≤ t ∧ H ≤ (t + 1) * a t := by
  refine ⟨max 2 H, le_max_left _ _, ?_⟩
  have hp : 1 ≤ a (max 2 H) := by
    have := term_pos (n := max 2 H - 1) (by omega)
    change 1 ≤ term (max 2 H - 1)
    omega
  have hm := Nat.mul_le_mul_left (max 2 H + 1) hp
  simp only [mul_one] at hm
  omega

/-- Proper minimum of the canonical one-based threshold set, also at `H=0`. -/
def canonicalThresholdLength (H : ℕ) : ℕ :=
  Nat.find (canonicalThreshold_exists H)

theorem canonicalThresholdLength_spec (H : ℕ) :
    2 ≤ canonicalThresholdLength H ∧
      H ≤ (canonicalThresholdLength H + 1) * a (canonicalThresholdLength H) :=
  Nat.find_spec (canonicalThreshold_exists H)

theorem canonicalThresholdLength_minimal (H t : ℕ) (ht : 2 ≤ t)
    (hlt : t < canonicalThresholdLength H) : (t + 1) * a t < H := by
  have := Nat.find_min (canonicalThreshold_exists H) hlt
  omega

theorem canonicalThresholdLength_le (H t : ℕ) (ht : 2 ≤ t)
    (hH : H ≤ (t + 1) * a t) : canonicalThresholdLength H ≤ t :=
  Nat.find_min' (canonicalThreshold_exists H) ⟨ht, hH⟩

/-- Every positive canonical block of this length contains a height at least K. -/
theorem canonical_block_has_large (K p : ℕ) (hK : 1 ≤ K) (hp : 2 ≤ p) :
    ∃ t, p ≤ t ∧ t < p + 3^(K-1) ∧ K ≤ a t := by
  by_contra! h
  have hb : ∀ t, p ≤ t → t < p + 3^(K-1) → a t ≤ K-1 := by
    intro t ht ht'
    have := h t ht ht'
    omega
  have := canonical_positive_block_length_le (K-1) p (3^(K-1)) hp hb
  have : 0 < 3^(K-1) := by positivity
  omega

/-- A threshold bound for any starting point already beyond H/K. -/
theorem canonicalThresholdLength_le_block (H K p : ℕ) (hK : 1 ≤ K)
    (hp : 2 ≤ p) (hHp : H ≤ p*K) :
    canonicalThresholdLength H ≤ p + 3^(K-1) - 1 := by
  obtain ⟨t, hpt, htp, hKt⟩ := canonical_block_has_large K p hK hp
  have ht : canonicalThresholdLength H ≤ t := by
    apply canonicalThresholdLength_le H t (by omega)
    calc
      H ≤ p*K := hHp
      _ ≤ (t+1)*a t := Nat.mul_le_mul (by omega) hKt
  omega

/-- The stated ceiling starting point yields the exact finite block bound. -/
theorem canonicalThresholdLength_le_ceiling (H K : ℕ) (hK : 1 ≤ K) :
    canonicalThresholdLength H ≤ max 2 ((H+K-1)/K) + 3^(K-1) - 1 := by
  apply canonicalThresholdLength_le_block H K _ hK (le_max_left _ _)
  have hdiv : H ≤ ((H+K-1)/K)*K := by
    have hrem := Nat.mod_lt (H+K-1) (by omega : 0 < K)
    have heq := Nat.mod_add_div (H+K-1) K
    have hsub : H + K - 1 + 1 = H + K := Nat.sub_add_cancel (by omega)
    nlinarith
  exact hdiv.trans (Nat.mul_le_mul_right K (le_max_right _ _))

/-- A slightly looser form avoids casts of ceiling division in the limit proof. -/
theorem canonicalThresholdLength_mul_le (H K : ℕ) (hK : 1 ≤ K) :
    K * canonicalThresholdLength H ≤ H + K * (2 + 3^(K-1)) := by
  have hHp : H ≤ (H/K+2)*K := by
    have hlt := (Nat.div_lt_iff_lt_mul (by omega : 0 < K)).mp
      (show H/K < H/K+1 by omega)
    nlinarith
  have hb := canonicalThresholdLength_le_block H K (H/K+2) hK
    (Nat.le_add_left 2 (H/K)) hHp
  have hm := Nat.mul_le_mul_left K (hb.trans (Nat.sub_le _ _))
  have hd := Nat.mul_div_le H K
  nlinarith

/-- The canonical proper minimum is sublinear in height. -/
theorem canonicalThresholdLength_div_tendsto_zero :
    Tendsto (fun H : ℕ => (canonicalThresholdLength H : ℝ) / (H : ℝ))
      atTop (nhds 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨K : ℕ, hK⟩ := exists_nat_gt (2 / ε)
  have hKpos : 0 < K := by
    have : (0 : ℝ) < K := lt_trans (by positivity : (0 : ℝ) < 2/ε) hK
    exact_mod_cast this
  have hKR : (0 : ℝ) < K := by exact_mod_cast hKpos
  have hrecip : 1 / (K : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hKR]
    have := (div_lt_iff₀ hε).mp hK
    nlinarith
  let C : ℝ := (2 + 3^(K-1) : ℕ)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (tendsto_const_div_atTop_nhds_zero_nat C) (ε/2) (by positivity)
  refine ⟨max N 1, ?_⟩
  intro H hH
  have hHR : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hc := hN H (by omega)
  rw [Real.dist_eq, sub_zero] at hc
  have hc' : C / (H : ℝ) < ε/2 := lt_of_le_of_lt (le_abs_self _) hc
  have hb : (K : ℝ) * (canonicalThresholdLength H : ℝ) ≤ (H : ℝ) + (K : ℝ)*C := by
    dsimp [C]
    exact_mod_cast canonicalThresholdLength_mul_le H K hKpos
  have hratio : (canonicalThresholdLength H : ℝ) / (H : ℝ) ≤
      1/(K : ℝ) + C/(H : ℝ) := by
    apply (div_le_iff₀ hHR).mpr
    have hkne := ne_of_gt hKR
    field_simp
    nlinarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  linarith

/-- Unconditional sublinear aggregate canonical threshold LENGTH, with denominator
`N`. This does not assert the differently normalized research condition or any
actual-window or replay-mass interpretation. -/
theorem canonicalThresholdLength_sum_div_tendsto_zero :
    Tendsto
      (fun N => ((∑ r ∈ spikeRecords N, canonicalThresholdLength (term r) : ℕ) : ℝ) /
        (N : ℝ)) atTop (nhds 0) :=
  spikeRecords_weight_sum_div_tendsto_zero canonicalThresholdLength
    canonicalThresholdLength_div_tendsto_zero

end
end Candidates.A400000Research
