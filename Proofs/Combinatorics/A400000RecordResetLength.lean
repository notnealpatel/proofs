module

public import Combinatorics.A400000RecordPacking

/-!
# Sublinear total guaranteed reset length for A400000

Strict record heights are distinct and their sum is at most `2 * N`.
Consequently every nonnegative natural weight sublinear in height has total
weight `o(N)` on these records. No average-height hypothesis is used.
The namespace preserves the API of the retained research definitions.
-/

@[expose] public section

set_option autoImplicit false

namespace Candidates.A400000Research

open Candidates.A400000GreedyVisibility
open Filter
open scoped Topology BigOperators

noncomputable section

/-- Guaranteed reset length K(H)=max{k : k(k-1)≤H}. -/
def spikeGuaranteedLength (H : ℕ) : ℕ :=
  ((Finset.range (H + 2)).filter (fun k => k * (k - 1) ≤ H)).sup id

def spikeRecords (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun r => 0 < r ∧ ∀ j < r, term j < term r)

/-- Different strict records have different heights. -/
theorem spikeRecords_term_injOn (N : ℕ) :
    Set.InjOn term (spikeRecords N) := by
  intro a ha b hb heq
  have ha' := (Finset.mem_filter.mp ha).2.2
  have hb' := (Finset.mem_filter.mp hb).2.2
  rcases lt_trichotomy a b with h | h | h
  · exact False.elim ((ne_of_lt (hb' a h)) heq)
  · exact h
  · exact False.elim ((ne_of_lt (ha' b h)) heq.symm)

/-- Sublinear weights have sublinear aggregate on strict records. The finite
small-height contribution is paid once per height, not once per index. -/
theorem spikeRecords_weight_sum_div_tendsto_zero (f : ℕ → ℕ)
    (hf : Tendsto (fun H => (f H : ℝ) / (H : ℝ)) atTop (nhds 0)) :
    Tendsto
      (fun N => ((∑ r ∈ spikeRecords N, f (term r) : ℕ) : ℝ) / (N : ℝ))
      atTop (nhds 0) := by
  classical
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hf (ε / 4) (by positivity)
  let M := max M₀ 1
  have hlarge (H : ℕ) (hH : M ≤ H) : (f H : ℝ) ≤ (ε / 4) * (H : ℝ) := by
    have hh := hM₀ H (le_trans (le_max_left _ _) hH)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hh
    have hpos : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
    exact (div_lt_iff₀ hpos).mp hh |>.le
  let C : ℝ := ∑ H ∈ Finset.range M, (f H : ℝ)
  have hC : Tendsto (fun N : ℕ => C / (N : ℝ)) atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat C
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hC (ε / 2) (by positivity)
  refine ⟨max N₀ 1, ?_⟩
  intro N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hsmall := hN₀ N (le_trans (le_max_left _ _) hN)
  rw [Real.dist_eq, sub_zero] at hsmall
  have hsmall' : C / (N : ℝ) < ε / 2 := lt_of_le_of_lt (le_abs_self _) hsmall
  let s := (spikeRecords N).filter (fun r => term r < M)
  have hlow : (∑ r ∈ s, (f (term r) : ℝ)) ≤ C := by
    have hinj : Set.InjOn term s := (spikeRecords_term_injOn N).mono
      (by intro r hr; exact (Finset.mem_filter.mp hr).1)
    rw [← Finset.sum_image (f := fun H => (f H : ℝ)) hinj]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro H hH
      rcases Finset.mem_image.mp hH with ⟨r, hr, rfl⟩
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
    · intro H _ _; positivity
  have hhigh :
      (∑ r ∈ (spikeRecords N).filter (fun r => ¬ term r < M), (f (term r) : ℝ)) ≤
        (ε / 4) * (∑ r ∈ spikeRecords N, (term r : ℝ)) := by
    calc
      _ ≤ ∑ r ∈ (spikeRecords N).filter (fun r => ¬ term r < M),
          (ε / 4) * (term r : ℝ) := by
        apply Finset.sum_le_sum
        intro r hr
        exact hlarge _ (by have := (Finset.mem_filter.mp hr).2; omega)
      _ ≤ ∑ r ∈ spikeRecords N, (ε / 4) * (term r : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro r _ _; positivity
      _ = _ := by rw [Finset.mul_sum]
  have hpack : (∑ r ∈ spikeRecords N, (term r : ℝ)) ≤ 2 * (N : ℝ) := by
    exact_mod_cast sum_strict_record_heights_lt_le N
  have htotal : (∑ r ∈ spikeRecords N, (f (term r) : ℝ)) ≤ C + (ε / 2) * N := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (spikeRecords N)
      (fun r => term r < M) (fun r => (f (term r) : ℝ))
    dsimp [s] at hlow
    nlinarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  push_cast
  calc
    _ ≤ (C + (ε / 2) * (N : ℝ)) / (N : ℝ) := (div_le_div_iff_of_pos_right hNpos).mpr htotal
    _ = C / (N : ℝ) + ε / 2 := by simp [add_div, ne_of_gt hNpos]
    _ < ε := by linarith

/-- The finite maximum is attained, including at height zero. -/
theorem spikeGuaranteedLength_mem (H : ℕ) :
    spikeGuaranteedLength H ∈ (Finset.range (H + 2)).filter (fun k => k * (k - 1) ≤ H) := by
  have hne : ((Finset.range (H + 2)).filter
      (fun k => k * (k - 1) ≤ H)).Nonempty := by
    refine ⟨0, ?_⟩
    simp
  simpa [spikeGuaranteedLength] using (Finset.sup_mem_of_nonempty hne (f := id))

/-- The defining quadratic inequality holds at the guaranteed length. -/
theorem spikeGuaranteedLength_mul_pred_le (H : ℕ) :
    spikeGuaranteedLength H * (spikeGuaranteedLength H - 1) ≤ H := by
  exact (Finset.mem_filter.mp (spikeGuaranteedLength_mem H)).2

/-- Every length satisfying the quadratic bound lies below the finite maximum. -/
theorem le_spikeGuaranteedLength (H k : ℕ) (hk : k * (k - 1) ≤ H) :
    k ≤ spikeGuaranteedLength H := by
  apply Finset.le_sup (f := id)
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · by_cases hk0 : k = 0
    · omega
    · have hpos : 0 < k := Nat.pos_of_ne_zero hk0
      have hsub : k - 1 ≤ H := by
        apply (show k - 1 ≤ k * (k - 1) by
          simpa [mul_comm] using Nat.le_mul_of_pos_right (k - 1) hpos).trans
        exact hk
      omega
  · exact hk

/-- Natural subtraction makes the zero-height guaranteed length equal to one. -/
theorem spikeGuaranteedLength_zero : spikeGuaranteedLength 0 = 1 := by
  have hlt := (Finset.mem_filter.mp (spikeGuaranteedLength_mem 0)).1
  have hle : 1 ≤ spikeGuaranteedLength 0 := le_spikeGuaranteedLength 0 1 (by simp)
  simp only [Finset.mem_range] at hlt
  omega

/-- The quadratic bound forces guaranteed length to be sublinear in height. -/
theorem spikeGuaranteedLength_div_tendsto_zero :
    Tendsto (fun H : ℕ => (spikeGuaranteedLength H : ℝ) / (H : ℝ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n : ℕ, hn⟩ := exists_nat_gt (1 / ε)
  filter_upwards [eventually_ge_atTop ((n + 1) * n)] with H hH
  have hnpos : 0 < n := by
    have : (0 : ℝ) < n := lt_trans (by positivity : (0 : ℝ) < 1 / ε) hn
    exact_mod_cast this
  have hHpos : 0 < H := lt_of_lt_of_le (by positivity : 0 < (n + 1) * n) hH
  have hk : n + 1 ≤ spikeGuaranteedLength H :=
    le_spikeGuaranteedLength H (n + 1) (by simpa using hH)
  have hkm : n ≤ spikeGuaranteedLength H - 1 := by omega
  have hepsn : 1 < ε * (n : ℝ) := by
    have := (div_lt_iff₀ hε).mp hn
    nlinarith
  have hfac : 1 < ε * ((spikeGuaranteedLength H - 1 : ℕ) : ℝ) := by
    have hkmR : (n : ℝ) ≤ ((spikeGuaranteedLength H - 1 : ℕ) : ℝ) := by exact_mod_cast hkm
    exact hepsn.trans_le (mul_le_mul_of_nonneg_left hkmR hε.le)
  have hkpos : (0 : ℝ) < spikeGuaranteedLength H := by
    exact_mod_cast (lt_of_lt_of_le (by omega : 0 < n + 1) hk)
  have hbR :
      (spikeGuaranteedLength H : ℝ) * ((spikeGuaranteedLength H - 1 : ℕ) : ℝ) ≤ (H : ℝ) := by
    exact_mod_cast spikeGuaranteedLength_mul_pred_le H
  have hratio : (spikeGuaranteedLength H : ℝ) / (H : ℝ) < ε := by
    rw [div_lt_iff₀ (by exact_mod_cast hHpos)]
    calc
      (spikeGuaranteedLength H : ℝ) = (spikeGuaranteedLength H : ℝ) * 1 := by ring
      _ < (spikeGuaranteedLength H : ℝ) * (ε * ((spikeGuaranteedLength H - 1 : ℕ) : ℝ)) :=
        mul_lt_mul_of_pos_left hfac hkpos
      _ = ε * ((spikeGuaranteedLength H : ℝ) * ((spikeGuaranteedLength H - 1 : ℕ) : ℝ)) := by ring
      _ ≤ ε * (H : ℝ) := mul_le_mul_of_nonneg_left hbR hε.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (by positivity)
    (by positivity))]
  exact hratio

/-- Unconditional sublinear total guaranteed reset length. This is the literal
length limit retained in `SpikeGuaranteedResetMassObligation`; it requires no
finite-average assumption and makes no claim about replay mass or exact windows. -/
theorem spikeGuaranteedLength_sum_div_tendsto_zero :
    Filter.Tendsto
      (fun N => ((∑ r ∈ spikeRecords N, spikeGuaranteedLength (term r) : ℕ) : ℝ) /
        (N : ℝ)) Filter.atTop (nhds 0) :=
  spikeRecords_weight_sum_div_tendsto_zero spikeGuaranteedLength
    spikeGuaranteedLength_div_tendsto_zero

end

end Candidates.A400000Research
