/-
# A211480: bounded signed triples and three-part partitions

This file records only the literal finite classes and the structural counting
conjecture.  No recurrence or universal counting formula is substituted.

Source: OEIS A211480 internal record, revision #44 (2023-06-10 08:09:08),
`%N`, `%C`, and `%O` fields; the canonical retrieval recorded beside this file
has SHA256 `72d32c18a8ab2af371841ada195f46f61648ca098643e9a257938e389c04e11f`.
The offset is `0,2`, so `n = 0` is retained.

`ℤ × ℤ × ℤ` is parsed by Lean as `ℤ × (ℤ × ℤ)`, so an element of
`signedTriples n` is written `(w, (x, y))` below.
-/
import Mathlib

set_option autoImplicit false

namespace Mining.Enumerative.A211480

/-- The signed integer triples `(w, x, y)` in the box `[-n,n]^3` satisfying
`w + 2*x + 3*y = 1`.  The nested product stores a triple as `(w, (x, y))`. -/
noncomputable def signedTriples (n : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  let interval : Finset ℤ := Finset.Icc (-(n : ℤ)) (n : ℤ)
  (interval.product (interval.product interval)).filter fun p =>
    p.1 + 2 * p.2.1 + 3 * p.2.2 = 1

/-- Cardinality of the literal bounded signed-triple class. -/
noncomputable def signedTripleCount (n : ℕ) : ℕ := (signedTriples n).card

/-- The ordinary, unordered partitions of `4*n+2` having exactly three
positive parts (multiplicities are allowed). -/
def threePartPartitions (n : ℕ) : Finset (Nat.Partition (4 * n + 2)) :=
  Finset.univ.filter fun p => p.parts.card = 3

/-- Cardinality of the literal three-part partition class. -/
def threePartCount (n : ℕ) : ℕ := (threePartPartitions n).card

/-- Structural A211480 target, including the boundary case `n = 0`. -/
theorem partition_conjecture (n : ℕ) : signedTripleCount n = threePartCount n := by
  sorry

/-- The literal printed closed formula, interpreted in `ℤ` before converting
back to `ℕ`; in particular, `2*n - 1` is not truncated natural subtraction. -/
def literalPrintedFormula : Prop :=
  ∀ n : ℕ, signedTripleCount n = (((2 * (n : ℤ) - 1) ^ 2 / 3).toNat)

/-- There is no signed triple at radius zero: its only candidate is `(0,0,0)`. -/
theorem signedTripleCount_zero : signedTripleCount 0 = 0 := by
  decide

/-- At radius one, the solutions are exactly three triples. -/
theorem signedTripleCount_one : signedTripleCount 1 = 3 := by
  decide

/-- The literal printed formula is already false at `n = 1`: its right side
is `((2*1-1)^2 / 3).toNat = 0`, while the actual count is `3`. -/
theorem literalPrintedFormula_false : ¬ literalPrintedFormula := by
  intro h
  have h1 := h 1
  rw [signedTripleCount_one] at h1
  norm_num at h1

end Mining.Enumerative.A211480
