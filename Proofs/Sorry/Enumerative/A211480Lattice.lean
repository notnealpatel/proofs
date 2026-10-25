import Mathlib

/-!
The actual three-coin lattice count supporting A211480.

`coinTriples k` is the finite class of ordered nonnegative (r,(s,t)) with
r+2s+3t = k; `mem_coinTriples` proves that the explicit coordinate ranges
0,…,k add no restriction. P(k) = `coinCount k` is its cardinality, not a
sequence specified by recurrence. At fixed t with 3t ≤ k, the explicit map
s ↦ (k−3t−2s,(s,t)) from range ((k−3t)/2+1) proves `card_slice`, including
the empty-weight solution. At k+6, separate t = 0, t = 1, and t ≥ 2;
the last region bijects with level k by t ↦ t−2. The first two slices sum
to k+6 by parity, yielding the proved universal recurrence
P(k+6) = P(k)+k+6.

Induction gives P(6q+r) = 3q²+(r+3)q+P(r) for every q,r. Kernel-reduced
seeds P(0..5) = [1,1,2,3,4,5] then give `coinCount_residue` for r < 6.
These proofs do not use A211480's admitted structural claim. The actual
partition/conjugation bridge is proved in `A211480Support`. The signed-box
shift, exhaustive complement decomposition and final three-case arithmetic
in `A211480Claims` are still needed before these formulas prove the main
source assertion; a recurrence for P alone does not identify S or T with P.
-/

set_option autoImplicit false

namespace Sorry.Enumerative.A211480Lattice

/-- Actual finite nonnegative solutions, with tuple convention `(r,(s,t))`. -/
def coinTriples (k : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range (k + 1)).product
    ((Finset.range (k + 1)).product (Finset.range (k + 1)))).filter
      (fun p => p.1 + 2 * p.2.1 + 3 * p.2.2 = k)

/-- The cardinality of the actual finite lattice class. -/
def coinCount (k : ℕ) : ℕ := (coinTriples k).card

@[simp] theorem mem_coinTriples (k : ℕ) (p : ℕ × ℕ × ℕ) :
    p ∈ coinTriples k ↔ p.1 + 2 * p.2.1 + 3 * p.2.2 = k := by
  rcases p with ⟨r, s, t⟩
  simp only [coinTriples, Finset.mem_filter, Finset.product_eq_sprod,
    Finset.mem_product, Finset.mem_range]
  omega

/-- Fixing the third coordinate leaves one solution for each admissible second
coordinate. This includes the empty-size solution when `k = t = 0`. -/
theorem card_slice (k t : ℕ) (ht : 3 * t ≤ k) :
    ((coinTriples k).filter (fun p => p.2.2 = t)).card =
      (k - 3 * t) / 2 + 1 := by
  symm
  calc
    (k - 3 * t) / 2 + 1 = (Finset.range ((k - 3 * t) / 2 + 1)).card := by simp
    _ = ((coinTriples k).filter (fun p => p.2.2 = t)).card := by
      apply Finset.card_bij (fun s _ => (k - 3 * t - 2 * s, (s, t)))
      · intro s hs
        simp only [Finset.mem_range] at hs
        simp only [Finset.mem_filter, mem_coinTriples]
        constructor
        · omega
        · trivial
      · intro a ha b hb hab
        exact congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) hab
      · intro p hp
        simp only [Finset.mem_filter, mem_coinTriples] at hp
        refine ⟨p.2.1, ?_, ?_⟩
        · simp only [Finset.mem_range]
          omega
        · rcases p with ⟨r, s, u⟩
          dsimp at hp ⊢
          have hr : k - 3 * t - 2 * s = r := by omega
          simp only [hr, hp.2]

/-- Subtracting two from the third coordinate bijects the tail at size `k+6`
with all solutions at size `k`. -/
theorem card_tail (k : ℕ) :
    ((coinTriples (k + 6)).filter (fun p => 2 ≤ p.2.2)).card = coinCount k := by
  symm
  unfold coinCount
  apply Finset.card_bij (fun p _ => (p.1, (p.2.1, p.2.2 + 2)))
  · intro p hp
    simp only [mem_coinTriples] at hp
    simp only [Finset.mem_filter, mem_coinTriples]
    constructor <;> omega
  · intro a ha b hb hab
    rcases a with ⟨r, s, t⟩
    rcases b with ⟨u, v, w⟩
    simp only [Prod.mk.injEq] at hab ⊢
    omega
  · intro p hp
    simp only [Finset.mem_filter, mem_coinTriples] at hp
    refine ⟨(p.1, (p.2.1, p.2.2 - 2)), ?_, ?_⟩
    · simp only [mem_coinTriples]
      omega
    · rcases p with ⟨r, s, t⟩
      dsimp at hp ⊢
      have h : t - 2 + 2 = t := by omega
      simp only [h]

/-- Exhaustive, disjoint decomposition by the third coordinate. -/
theorem card_decomposition (k : ℕ) :
    (coinTriples k).card =
      ((coinTriples k).filter (fun p => p.2.2 = 0)).card +
      ((coinTriples k).filter (fun p => p.2.2 = 1)).card +
      ((coinTriples k).filter (fun p => 2 ≤ p.2.2)).card := by
  have h0 := (coinTriples k).card_filter_add_card_filter_not (fun p => p.2.2 = 0)
  have h1 := ((coinTriples k).filter (fun p => p.2.2 ≠ 0)).card_filter_add_card_filter_not
    (fun p => p.2.2 = 1)
  have hone : ((coinTriples k).filter (fun p => p.2.2 ≠ 0)).filter
      (fun p => p.2.2 = 1) = (coinTriples k).filter (fun p => p.2.2 = 1) := by
    ext p : 1
    simp only [Finset.mem_filter, mem_coinTriples]
    omega
  have htail : ((coinTriples k).filter (fun p => p.2.2 ≠ 0)).filter
      (fun p => ¬ p.2.2 = 1) = (coinTriples k).filter (fun p => 2 ≤ p.2.2) := by
    ext p : 1
    simp only [Finset.mem_filter, mem_coinTriples]
    omega
  calc
    (coinTriples k).card =
        ((coinTriples k).filter (fun p => p.2.2 = 0)).card +
        ((coinTriples k).filter (fun p => p.2.2 ≠ 0)).card := h0.symm
    _ = _ := by rw [← h1, hone, htail]; omega

/-- Universal six-step recurrence for the actual finite lattice count. -/
theorem coinCount_add_six (k : ℕ) : coinCount (k + 6) = coinCount k + k + 6 := by
  have h := card_decomposition (k + 6)
  rw [card_slice (k + 6) 0 (by omega), card_slice (k + 6) 1 (by omega),
    card_tail k] at h
  unfold coinCount
  unfold coinCount at h
  omega

/-- Iterating the proved recurrence, without replacing the finite class by a
recursively defined sequence. The identity actually holds for every `r`. -/
theorem coinCount_six_mul_add (q r : ℕ) :
    coinCount (6 * q + r) = 3 * q ^ 2 + (r + 3) * q + coinCount r := by
  induction q with
  | zero => simp
  | succ q ih =>
      calc
        coinCount (6 * (q + 1) + r) = coinCount (6 * q + r + 6) := by
          congr 1
          omega
        _ = coinCount (6 * q + r) + (6 * q + r) + 6 := coinCount_add_six _
        _ = 3 * (q + 1) ^ 2 + (r + 3) * (q + 1) + coinCount r := by
          rw [ih]
          ring

/-- The six seed counts are `[1,1,2,3,4,5]`. These finite computations use
ordinary kernel reduction, not native evaluation. -/
theorem coinCount_small (r : ℕ) (hr : r < 6) : coinCount r = max r 1 := by
  interval_cases r <;> decide

/-- Complete residue-class formula for the actual lattice count. -/
theorem coinCount_residue (q r : ℕ) (hr : r < 6) :
    coinCount (6 * q + r) = 3 * q ^ 2 + (r + 3) * q + max r 1 := by
  rw [coinCount_six_mul_add, coinCount_small r hr]

#check Finset.card_bij
#check Finset.card_filter_add_card_filter_not
#check Finset.mem_product
#check Finset.product_eq_sprod
#check Finset.card_range
#print coinTriples
#print coinCount
#check coinCount_add_six
#check coinCount_residue
#print axioms mem_coinTriples
#print axioms card_slice
#print axioms card_tail
#print axioms card_decomposition
#print axioms coinCount_add_six
#print axioms coinCount_six_mul_add
#print axioms coinCount_small
#print axioms coinCount_residue

end Sorry.Enumerative.A211480Lattice
