/-
# Record barriers and packing for A400000

A weak global record blocks every older source at trial height `t`, for
`0 < t < term q`. First-crossing minimality then forces `term (q+t) ≤ t`.
Record spacing pays for all completed record heights; the last height is
paid separately by the pointwise index bound. No average-height hypothesis
or replay interpretation is used.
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

/-- At trial height `t` after a weak record `q`, the intervening record
blocks every source strictly older than `q`. The visibility row, in variables
`(term i, term q, t)`, has coefficients `(t, -(q+t-i), q-i)` and right side zero.
Its slack factors as `t * (term i - term q) + (q-i) * (t-term q) < 0`. -/
theorem record_barrier_not_visible {q t i : ℕ}
    (hrecord : ∀ j < q, term j ≤ term q)
    (ht : 0 < t) (htH : t < term q) (hi : i < q) :
    ¬ Visible (prefixTerms (q + t)) t i := by
  intro hv
  have hrow := hv.2 q hi (by simpa using ht)
  simp only [prefixTerms_length] at hrow
  rw [prefixTerms_getD (by omega : q < q + t),
    prefixTerms_getD (by omega : i < q + t)] at hrow
  have hold : (term i : ℤ) ≤ (term q : ℤ) := by exact_mod_cast hrecord i hi
  have hgap : (0 : ℤ) < (q : ℤ) - (i : ℤ) := by omega
  have hlow : (t : ℤ) - (term q : ℤ) < 0 := by omega
  have hfirst : (t : ℤ) * ((term i : ℤ) - (term q : ℤ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
  have hsecond := mul_neg_of_pos_of_neg hgap hlow
  push_cast at hrow
  nlinarith

/-- Only the `t` local sources can be visible at the barrier trial. -/
theorem record_barrier_count_le {q t : ℕ}
    (hrecord : ∀ j < q, term j ≤ term q)
    (ht : 0 < t) (htH : t < term q) :
    count (prefixTerms (q + t)) t ≤ t := by
  classical
  have hsub : visibleIndices (prefixTerms (q + t)) t ⊆ Finset.Ico q (q + t) := by
    intro i hi
    have hv := (mem_visibleIndices _ _ _).1 hi
    have hn : i < q + t := by simpa using hv.1
    have hq : q ≤ i := by
      by_contra h
      exact record_barrier_not_visible hrecord ht htH (by omega) hv
    exact Finset.mem_Ico.mpr ⟨hq, hn⟩
  have hc := Finset.card_le_card hsub
  simpa [count] using hc

/-- First-crossing minimality turns the geometric barrier into an actual bound
on the canonical sequence, not merely a bound on a trial count. -/
theorem term_add_le_of_weak_record {q t : ℕ}
    (hrecord : ∀ j < q, term j ≤ term q)
    (ht : 0 < t) (htH : t < term q) : term (q + t) ≤ t := by
  by_contra h
  have hlo := lt_count_of_lt_nextHeight (prefixTerms (q + t))
    (show t < nextHeight (prefixTerms (q + t)) by simpa [term] using h)
  have hcount := record_barrier_count_le hrecord ht htH
  omega

/-- Any later weak global record is at least the earlier record's height away.
Strict records are included, since their defining inequalities imply weak ones. -/
theorem weak_record_spacing {q p : ℕ}
    (hq : ∀ j < q, term j ≤ term q)
    (hp : ∀ j < p, term j ≤ term p) (hqp : q < p) :
    term q ≤ p - q := by
  by_contra h
  have ht : 0 < p - q := by omega
  have htH : p - q < term q := by omega
  have hb := term_add_le_of_weak_record hq ht htH
  have heq : q + (p - q) = p := by omega
  rw [heq] at hb
  have hrec := hp q hqp
  omega

/-- Completed strict-record heights before a weak record fit in its index.
This finite statement requires no enumeration of infinite records. -/
theorem sum_strict_record_heights_before_record (s : Finset ℕ) {p : ℕ}
    (hp : ∀ j < p, term j ≤ term p)
    (hs : ∀ q ∈ s, 0 < q ∧ q < p ∧ ∀ j < q, term j < term q) :
    ∑ q ∈ s, term q ≤ p := by
  classical
  induction s using Finset.induction_on_max generalizing p with
  | empty => simp
  | insert a s hmax ih =>
    have ha := hs a (Finset.mem_insert_self _ _)
    have hwa : ∀ j < a, term j ≤ term a := fun j hj => (ha.2.2 j hj).le
    have hsum := ih hwa (fun q hq =>
      ⟨(hs q (Finset.mem_insert_of_mem hq)).1, hmax q hq,
        (hs q (Finset.mem_insert_of_mem hq)).2.2⟩)
    have hspace := weak_record_spacing hwa hp ha.2.1
    have hnot : a ∉ s := by intro h; exact (lt_irrefl a) (hmax a h)
    rw [Finset.sum_insert hnot]
    omega

/-- Packing for any finite set of positive strict global records below `N`.
The unfinished last record is paid by `term q ≤ q`, not by a future gap. -/
theorem sum_strict_record_heights_le (s : Finset ℕ) (N : ℕ)
    (hs : ∀ q ∈ s, 0 < q ∧ q < N ∧ ∀ j < q, term j < term q) :
    ∑ q ∈ s, term q ≤ 2 * N := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  let m := s.max' hne
  have hm : m ∈ s := Finset.max'_mem s hne
  have hmr := hs m hm
  have hsum := sum_strict_record_heights_before_record (s.erase m)
    (fun j hj => (hmr.2.2 j hj).le) (by
      intro q hq
      have hmem := (Finset.mem_erase.mp hq).2
      have hle : q ≤ m := Finset.le_max' s q hmem
      exact ⟨(hs q hmem).1, lt_of_le_of_ne hle (Finset.mem_erase.mp hq).1,
        (hs q hmem).2.2⟩)
  have heq := Finset.sum_erase_add s term hm
  have hb := term_le_index m
  omega

/-- The strict-record predicate matches the positive indices below `N`:
`0 < q < N` and every earlier canonical term is strictly smaller. -/
theorem sum_strict_record_heights_lt_le (N : ℕ) :
    ∑ q ∈ (Finset.range N).filter
      (fun q => 0 < q ∧ ∀ j < q, term j < term q), term q ≤ 2 * N := by
  classical
  apply sum_strict_record_heights_le
  intro q hq
  rcases Finset.mem_filter.mp hq with ⟨hN, hpos, hrecord⟩
  exact ⟨hpos, Finset.mem_range.mp hN, hrecord⟩

end Candidates.A400000GreedyVisibility
