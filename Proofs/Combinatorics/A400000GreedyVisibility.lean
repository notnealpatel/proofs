/-
# A400000: foundations for the greedy visibility sequence

A prefix consists of points `(i, l[i])`, with zero-based horizontal coordinates.
A candidate `(l.length, h)` sees a previous point exactly when every intervening
point lies on or below the joining segment. Collinearity therefore counts as
visibility. All geometric subtraction and multiplication take place in `ℤ`.

The least height whose visibility count is at most its height is a fixed point,
and is the least fixed point. This defines the infinite greedy sequence, with
`term 0 = 0` corresponding to the OEIS term `a(1) = 0`.
No asymptotic assertion about A400000 is proved or assumed here.
-/
module

public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace Candidates.A400000GreedyVisibility

/-- Visibility from the new point to index `i`. The bound on `i` is part of the
predicate; `getD` is only used at indices strictly within the prefix. -/
def Visible (l : List ℕ) (h i : ℕ) : Prop :=
  i < l.length ∧ ∀ k : ℕ, i < k → k < l.length →
    ((l.length : ℤ) - (i : ℤ)) * (l.getD k 0 : ℤ) ≤
      ((l.length : ℤ) - (k : ℤ)) * (l.getD i 0 : ℤ) +
        ((k : ℤ) - (i : ℤ)) * (h : ℤ)

/-- The finite set of visible previous indices, counting collinear points. -/
noncomputable def visibleIndices (l : List ℕ) (h : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range l.length).filter (Visible l h)

/-- The number of points visible from a candidate height. -/
noncomputable def count (l : List ℕ) (h : ℕ) : ℕ :=
  (visibleIndices l h).card

@[simp] theorem mem_visibleIndices (l : List ℕ) (h i : ℕ) :
    i ∈ visibleIndices l h ↔ Visible l h i := by
  classical
  simp only [visibleIndices, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

/-- Raising the candidate height cannot destroy visibility. -/
theorem visible_mono (l : List ℕ) {h H i : ℕ} (hh : h ≤ H)
    (hi : Visible l h i) : Visible l H i := by
  refine ⟨hi.1, ?_⟩
  intro k hik hkn
  have hk : (0 : ℤ) ≤ (k : ℤ) - (i : ℤ) := by omega
  have hh' : (h : ℤ) ≤ (H : ℤ) := by exact_mod_cast hh
  have hm := mul_le_mul_of_nonneg_left hh' hk
  have hv := hi.2 k hik hkn
  linarith

theorem visibleIndices_mono (l : List ℕ) {h H : ℕ} (hh : h ≤ H) :
    visibleIndices l h ⊆ visibleIndices l H := by
  intro i hi
  exact (mem_visibleIndices l H i).2 (visible_mono l hh ((mem_visibleIndices l h i).1 hi))

theorem count_mono (l : List ℕ) : Monotone (count l) := by
  intro h H hh
  exact Finset.card_le_card (visibleIndices_mono l hh)

/-- A candidate can see at most all the points of the prefix. -/
theorem count_le_length (l : List ℕ) (h : ℕ) : count l h ≤ l.length := by
  classical
  unfold count visibleIndices
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range _)

/-- The length itself is already above (or at) the count, so a crossing exists
without any large-height geometric estimate. -/
theorem exists_count_le (l : List ℕ) : ∃ h, count l h ≤ h :=
  ⟨l.length, count_le_length l l.length⟩

open Classical in
/-- The first height at which the visibility count is at most the height. -/
noncomputable def nextHeight (l : List ℕ) : ℕ := Nat.find (exists_count_le l)

theorem count_nextHeight_le (l : List ℕ) : count l (nextHeight l) ≤ nextHeight l := by
  classical
  exact Nat.find_spec (exists_count_le l)

/-- Every smaller height sees strictly more points than its own height. -/
theorem lt_count_of_lt_nextHeight (l : List ℕ) {h : ℕ} (hh : h < nextHeight l) :
    h < count l h := by
  classical
  exact Nat.lt_of_not_ge (Nat.find_min (exists_count_le l) hh)

/-- At the first crossing the count equals the height. The nonzero case uses
the discrete predecessor, not merely monotonicity or boundedness. -/
theorem count_nextHeight (l : List ℕ) : count l (nextHeight l) = nextHeight l := by
  have hle := count_nextHeight_le l
  by_cases hzero : nextHeight l = 0
  · omega
  have hprev := lt_count_of_lt_nextHeight l (h := nextHeight l - 1) (by omega)
  have hmono := count_mono l (show nextHeight l - 1 ≤ nextHeight l by omega)
  omega

/-- The selected height is the least fixed point of the visibility count. -/
theorem nextHeight_le_of_fixed (l : List ℕ) {h : ℕ} (hh : count l h = h) :
    nextHeight l ≤ h := by
  classical
  exact Nat.find_min' (exists_count_le l) hh.le

theorem nextHeight_le_length (l : List ℕ) : nextHeight l ≤ l.length := by
  rw [← count_nextHeight l]
  exact count_le_length l _

/-- The last point of a nonempty prefix is always visible: no point intervenes. -/
theorem last_visible (l : List ℕ) (hl : 0 < l.length) (h : ℕ) :
    Visible l h (l.length - 1) := by
  refine ⟨by omega, ?_⟩
  intro k hik hkn
  omega

theorem count_pos (l : List ℕ) (hl : 0 < l.length) (h : ℕ) : 0 < count l h := by
  apply Finset.card_pos.mpr
  exact ⟨l.length - 1, (mem_visibleIndices _ _ _).2 (last_visible l hl h)⟩

theorem nextHeight_pos (l : List ℕ) (hl : 0 < l.length) : 0 < nextHeight l := by
  rw [← count_nextHeight l]
  exact count_pos l hl _

/-- For a nonempty prefix, lowering the chosen height `A` by one still sees
exactly `A` points (although `A - 1` is not a fixed point). -/
theorem count_unit_lowering (l : List ℕ) (hl : 0 < l.length) :
    count l (nextHeight l - 1) = nextHeight l := by
  have hp := nextHeight_pos l hl
  have hprev := lt_count_of_lt_nextHeight l (h := nextHeight l - 1) (by omega)
  have hmono := count_mono l (show nextHeight l - 1 ≤ nextHeight l by omega)
  have heq := count_nextHeight l
  omega

/-- The nested visible sets at the selected height and one unit below are equal. -/
theorem visibleIndices_unit_lowering (l : List ℕ) (hl : 0 < l.length) :
    visibleIndices l (nextHeight l - 1) = visibleIndices l (nextHeight l) := by
  apply Finset.eq_of_subset_of_card_le (visibleIndices_mono l (Nat.sub_le _ _))
  change count l (nextHeight l) ≤ count l (nextHeight l - 1)
  rw [count_nextHeight, count_unit_lowering l hl]

/-- Quantitative integer clearance: each visible intervening point has vertical
cross-product slack at least `k - i` at the chosen height. -/
theorem selected_clearance (l : List ℕ) (hl : 0 < l.length) {i k : ℕ}
    (hi : Visible l (nextHeight l) i) (hik : i < k) (hkn : k < l.length) :
    ((l.length : ℤ) - (i : ℤ)) * (l.getD k 0 : ℤ) + ((k : ℤ) - (i : ℤ)) ≤
      ((l.length : ℤ) - (k : ℤ)) * (l.getD i 0 : ℤ) +
        ((k : ℤ) - (i : ℤ)) * (nextHeight l : ℤ) := by
  have hmem := (mem_visibleIndices l (nextHeight l) i).2 hi
  rw [← visibleIndices_unit_lowering l hl] at hmem
  have hv := ((mem_visibleIndices _ _ _).1 hmem).2 k hik hkn
  have hp := nextHeight_pos l hl
  have hcast : ((nextHeight l - 1 : ℕ) : ℤ) = (nextHeight l : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ nextHeight l)]
    norm_num
  rw [hcast] at hv
  nlinarith

/-- In particular, visibility at a selected height is strictly above every
intervening point; collinearity is allowed in the definition, but cannot occur
at a nonempty greedy step. -/
theorem selected_strict_clearance (l : List ℕ) (hl : 0 < l.length) {i k : ℕ}
    (hi : Visible l (nextHeight l) i) (hik : i < k) (hkn : k < l.length) :
    ((l.length : ℤ) - (i : ℤ)) * (l.getD k 0 : ℤ) <
      ((l.length : ℤ) - (k : ℤ)) * (l.getD i 0 : ℤ) +
        ((k : ℤ) - (i : ℤ)) * (nextHeight l : ℤ) := by
  have hc := selected_clearance l hl hi hik hkn
  have hk : (i : ℤ) < (k : ℤ) := by exact_mod_cast hik
  linarith

/-- The recursively constructed list of the first `n` terms. -/
noncomputable def prefixTerms : ℕ → List ℕ
  | 0 => []
  | n + 1 => prefixTerms n ++ [nextHeight (prefixTerms n)]

/-- Zero-indexed greedy term: `term n` is the OEIS value `a(n+1)`. -/
noncomputable def term (n : ℕ) : ℕ := nextHeight (prefixTerms n)

/-- The OEIS one-based notation. `a 0` is unused; all statements use `a(n+1)`. -/
noncomputable def a (n : ℕ) : ℕ := term (n - 1)

@[simp] theorem a_succ (n : ℕ) : a (n + 1) = term n := by
  simp [a]

/-- The recursion really builds the finite prefix of the infinite sequence. -/
theorem prefixTerms_eq (n : ℕ) : prefixTerms n = (List.range n).map term := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefixTerms, List.range_succ, List.map_append, ← ih]
    rfl

@[simp] theorem prefixTerms_length (n : ℕ) : (prefixTerms n).length = n := by
  simp [prefixTerms_eq]

@[simp] theorem term_zero : term 0 = 0 := by
  have h := nextHeight_le_length ([] : List ℕ)
  change nextHeight [] = 0
  simpa using h

/-- The required OEIS starting value. -/
@[simp] theorem a_one : a 1 = 0 := by
  simp

/-- Every selected term is its actual finite-prefix visibility count, and every
smaller nonnegative height has count strictly greater than height. -/
theorem term_isLeast (n : ℕ) :
    count ((List.range n).map term) (term n) = term n ∧
      ∀ h < term n, h < count ((List.range n).map term) h := by
  rw [← prefixTerms_eq]
  exact ⟨count_nextHeight _, fun h hh => lt_count_of_lt_nextHeight _ hh⟩

/-- The sequence is bounded pointwise by the number of earlier points. -/
theorem term_le_index (n : ℕ) : term n ≤ n := by
  have h := nextHeight_le_length (prefixTerms n)
  simpa [term] using h

/-- After the initial zero, every term is positive. -/
theorem term_pos {n : ℕ} (hn : 0 < n) : 0 < term n := by
  apply nextHeight_pos
  simpa using hn

/-- An explicit existence statement for the infinite greedy sequence, including
least-fixed-point minimality rather than a hypothetical recursion assumption. -/
theorem exists_greedy : ∃ f : ℕ → ℕ, f 0 = 0 ∧ ∀ n,
    count ((List.range n).map f) (f n) = f n ∧
      ∀ h < f n, h < count ((List.range n).map f) h :=
  ⟨term, term_zero, term_isLeast⟩

end Candidates.A400000GreedyVisibility
