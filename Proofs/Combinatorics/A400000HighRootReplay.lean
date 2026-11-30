/-
# Finite high-root replay for A400000

A sufficiently high initial root forces any prescribed finite initial segment
of the seeded greedy recursion to replay the canonical sequence shifted up by
one. The bound is pointwise and finite; no asymptotic assertion is assumed.
-/
module

public import Combinatorics.A400000HighRootGeometry

@[expose] public section

set_option autoImplicit false

namespace Candidates.A400000GreedyVisibility

/-- An exact positive-height count shift transfers the least selected height.
The nonempty-prefix hypothesis excludes the candidate height zero. -/
theorem nextHeight_eq_add_one_of_count (l s : List ℕ) (hs : 0 < s.length)
    (hc : ∀ h, count s (h + 1) = count l h + 1) :
    nextHeight s = nextHeight l + 1 := by
  have hle : nextHeight s ≤ nextHeight l + 1 := by
    apply nextHeight_le_of_fixed
    rw [hc, count_nextHeight]
  have hp := nextHeight_pos s hs
  have hge : nextHeight l + 1 ≤ nextHeight s := by
    by_contra hn
    have hsmall : nextHeight s - 1 < nextHeight l := by omega
    have hstrict := lt_count_of_lt_nextHeight l hsmall
    have heq := hc (nextHeight s - 1)
    have hpred : nextHeight s - 1 + 1 = nextHeight s := by omega
    rw [hpred, count_nextHeight] at heq
    omega
  exact Nat.le_antisymm hle hge

/-- Prefix of the greedy recursion started at height `H`, including the root.
Thus `seededPrefix H n` has root followed by the first `n` selected terms. -/
noncomputable def seededPrefix (H : ℕ) : ℕ → List ℕ
  | 0 => [H]
  | n + 1 => seededPrefix H n ++ [nextHeight (seededPrefix H n)]

/-- The seeded sequence, with the root at index zero. -/
noncomputable def seededTerm (H : ℕ) : ℕ → ℕ
  | 0 => H
  | n + 1 => nextHeight (seededPrefix H n)

@[simp] theorem seededTerm_zero (H : ℕ) : seededTerm H 0 = H := rfl

@[simp] theorem seededTerm_succ (H n : ℕ) :
    seededTerm H (n + 1) = nextHeight (seededPrefix H n) := rfl

@[simp] theorem seededPrefix_length (H n : ℕ) : (seededPrefix H n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [seededPrefix, ih]

/-- The recursion uses exactly its earlier terms, with no indexing offset. -/
theorem seededPrefix_eq (H n : ℕ) :
    seededPrefix H n = (List.range (n + 1)).map (seededTerm H) := by
  induction n with
  | zero => simp [seededPrefix, seededTerm]
  | succ n ih =>
    rw [seededPrefix, List.range_succ, List.map_append, ← ih]
    rfl

/-- The next seeded term is selected from precisely indices `0, …, n`.
In particular the first positive-index term uses only the root `[H]`. -/
theorem seededTerm_recursion (H n : ℕ) :
    seededTerm H (n + 1) = nextHeight ((List.range (n + 1)).map (seededTerm H)) := by
  rw [seededTerm_succ, seededPrefix_eq]

/-- Each canonical prefix lookup is the corresponding zero-indexed term. -/
theorem prefixTerms_getD (n k : ℕ) (hk : k < n) :
    (prefixTerms n).getD k 0 = term k := by
  simp [prefixTerms_eq, hk]

/-- A high root adds exactly one to the selected height of any finite prefix.
The root is visible at height one and hence at every positive trial height;
internal visibility is the original count after subtracting one from height. -/
theorem highRoot_nextHeight (l : List ℕ) (H : ℕ) (hH : 1 ≤ H)
    (hbound : ∀ k, k < l.length → 1 + (k + 2) * l.getD k 0 ≤ H) :
    nextHeight (H :: l.map (fun x => x + 1)) = nextHeight l + 1 := by
  apply nextHeight_eq_add_one_of_count l _ (by simp)
  intro h
  apply highRoot_count
  exact visible_mono _ (by omega : 1 ≤ h + 1)
    (highRoot_visible_root l H hH hbound)

/-- Canonical-prefix version of the one-step transfer, expressed using the
OEIS one-based indexing in the height bound. -/
theorem highRoot_nextHeight_prefix (H n : ℕ) (hH : 1 ≤ H)
    (hbound : ∀ k, 1 ≤ k → k < n + 1 → 1 + (k + 1) * a k ≤ H) :
    nextHeight (H :: (prefixTerms n).map (fun x => x + 1)) = term n + 1 := by
  change nextHeight (H :: (prefixTerms n).map (fun x => x + 1)) =
    nextHeight (prefixTerms n) + 1
  apply highRoot_nextHeight _ H hH
  intro k hk
  have hkn : k < n := by simpa using hk
  rw [prefixTerms_getD n k hkn]
  simpa [a_succ, Nat.add_assoc] using hbound (k + 1) (by omega) (by omega)

/-- Every seeded prefix through the finite horizon is the root followed by the
canonical prefix shifted up by one. The premise only bounds source terms
strictly before the horizon. -/
theorem seededPrefix_replay (H L : ℕ) (hH : 1 ≤ H)
    (hbound : ∀ k, 1 ≤ k → k < L → 1 + (k + 1) * a k ≤ H)
    (n : ℕ) (hn : n ≤ L) :
    seededPrefix H n = H :: (prefixTerms n).map (fun x => x + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have heq := ih (by omega : n ≤ L)
    have hstep := highRoot_nextHeight_prefix H n hH
      (fun k hk hkn => hbound k hk (by omega))
    rw [seededPrefix, heq, hstep, prefixTerms, List.map_append]
    rfl

/-- Finite high-root replay: for `1 ≤ t ≤ L`, the seeded height is `a t + 1`.
The pointwise bound is equivalent to the requested finite-maximum sufficient
bound (with a separate `1 ≤ H` for an empty range). This theorem makes no
claim about any unbounded or asymptotic replay. -/
theorem highRoot_replay (H L : ℕ) (_hL : 1 ≤ L) (hH : 1 ≤ H)
    (hbound : ∀ k, 1 ≤ k → k < L → 1 + (k + 1) * a k ≤ H)
    (t : ℕ) (ht : 1 ≤ t) (htL : t ≤ L) :
    seededTerm H t = a t + 1 := by
  cases t with
  | zero => omega
  | succ n =>
    rw [seededTerm_succ, seededPrefix_replay H L hH hbound n (by omega)]
    rw [highRoot_nextHeight_prefix H n hH
      (fun k hk hkn => hbound k hk (by omega)), a_succ]

end Candidates.A400000GreedyVisibility
