import Sorry.Mining.NumberTheory.GraphClaims
import Mathlib.Computability.RE

/-!
# New conjectural assertions in Booker, arXiv:1107.3318v2

See `MullinSecondSourceAudit.md` for the complete source inventory, including
resolved historical questions and polarity-free recursiveness questions.
The largest-factor object is REUSED, not replaced by an arbitrary sequence.
Every source conjecture below is deliberately admitted, not proved.
-/
set_option autoImplicit false

namespace MullinSecondClaims

open EuclidMullinGraphClaims Filter
open scoped Topology

/-- Lean index `n` is source `P_{n+1}`; the imported prefix node at zero is 1. -/
def largestTerm (n : ℕ) : ℕ := largestPrimeFactor (rightmostNode n + 1)

/-- Actual membership in Mullin's second sequence. -/
def largestOccurs (q : ℕ) : Prop := ∃ n : ℕ, largestTerm n = q

/-- Source's polarity-free second recursiveness question. This proposition is
NOT asserted as a theorem. Computability is not mere classical decidability. -/
def secondMembershipIsRecursive : Prop := ComputablePred largestOccurs

/-- Source's corresponding first-sequence question, also not an asserted answer.
No change is made to the accepted finite-seed C2 interpretation. -/
def firstMembershipIsRecursive : Prop :=
  ComputablePred (fun q : ℕ => ∃ n : ℕ, EuclidMullinClaims.euclidMullin n = q)

theorem largestTerm_prime (n : ℕ) : Nat.Prime (largestTerm n) := by
  exact (largestPrimeFactor_spec _ (by have := rightmostNode_pos n; omega)).1

theorem largestTerm_dvd (n : ℕ) : largestTerm n ∣ rightmostNode n + 1 := by
  exact (largestPrimeFactor_spec _ (by have := rightmostNode_pos n; omega)).2

theorem largestTerm_zero : largestTerm 0 = 2 := by
  norm_num [largestTerm, rightmostNode, largestPrimeFactor]

theorem prefix_product (n : ℕ) :
    rightmostNode n = (Finset.range n).prod largestTerm := by
  induction n with
  | zero => simp [rightmostNode]
  | succ n ih => rw [Finset.prod_range_succ, ← ih]; rfl

/-- Finite prime-prefix set; only the first `N` computed labels are used. -/
def knownPrimes (N : ℕ) : Finset ℕ := (Finset.range N).image largestTerm

/-- Odd prime fundamental discriminant with absolute value `p`.
It is used as a character row only when `p` is an odd prime. -/
def signedPrimeDiscriminant (p : ℕ) : ℤ :=
  if p % 4 = 1 then (p : ℤ) else -(p : ℤ)

/-- Columns for the source's Cox--van der Poorten parity system: every prime
at most the target `q` which is absent from the computed prefix. -/
def cvCandidates (N q : ℕ) : Finset (Fin (q + 1)) :=
  Finset.univ.filter (fun p => Nat.Prime p.val ∧ p.val ∉ knownPrimes N)

/-- N≥1 really removes the even prime before any certificate uses Jacobi. -/
theorem two_mem_knownPrimes (N : ℕ) (hN : 1 ≤ N) : 2 ∈ knownPrimes N := by
  apply Finset.mem_image.mpr
  exact ⟨0, Finset.mem_range.mpr (by omega), largestTerm_zero⟩

/-- Every candidate denominator is prime and is not 2. No Jacobi-at-two
convention is used in the CV conjecture. -/
theorem cvCandidate_prime_ne_two (N q : ℕ) (hN : 1 ≤ N)
    (p : Fin (q + 1)) (hp : p ∈ cvCandidates N q) :
    Nat.Prime p.val ∧ p.val ≠ 2 := by
  obtain ⟨_, hprime, hnot⟩ := Finset.mem_filter.mp hp
  refine ⟨hprime, ?_⟩
  intro heq
  exact hnot (heq ▸ two_mem_knownPrimes N hN)

/-- A literal finite sign product. Only the candidate columns affect it.
Jacobi agrees with the source's Kronecker on the odd prime denominators here;
`N ≥ 1` removes 2 before this system is used in a certificate. -/
def cvSignProduct (N q : ℕ) (d : ℤ) (e : Fin (q + 1) → Bool) : ℤ :=
  (cvCandidates N q).prod (fun p => jacobiSym d p.val ^ (e p).toNat)

/-- Compatibility of all parity constraints at a finite computed prefix:
row `-4` has sign -1, each odd known-prime discriminant row has sign +1.
This is equivalent to the finite linear system over F₂ described in §3;
that equivalence and exclusion soundness are NOT kernel-proved in this file. -/
def cvParityConsistent (N q : ℕ) : Prop :=
  ∃ e : Fin (q + 1) → Bool,
    cvSignProduct N q (-4) e = -1 ∧
      ∀ i : ℕ, i < N → largestTerm i ≠ 2 →
        cvSignProduct N q (signedPrimeDiscriminant (largestTerm i)) e = 1

/-- A concrete finite-stage CV exclusion certificate, not a dummy predicate
encoding nonmembership. It only inspects finitely many actual orbit terms and
finitely many character values. Exhausting all Boolean assignments is possible. -/
def cvExclusionCertificate (N q : ℕ) : Prop :=
  1 ≤ N ∧ q ∉ knownPrimes N ∧ ¬ cvParityConsistent N q

/-- §1 footnote, source indices n≥1 translated by n↦n+1.
Infinitely many DISTINCT indices have a strict downward step. -/
theorem infinitely_many_descents :
    Set.Infinite {n : ℕ | largestTerm (n + 1) < largestTerm n} := by
  sorry

/-- Cox--van der Poorten conjecture, §1 and the actual §3 parity method:
for every omitted prime that method eventually excludes it. Occurring primes
are already semidecided by generating the orbit. This does not assert that
Booker's later generalized modulo-P_i procedure is the original CV method. -/
theorem cv_method_eventually_excludes_every_omitted_prime :
    ∀ q : ℕ, Nat.Prime q → ¬ largestOccurs q →
      ∃ N : ℕ, cvExclusionCertificate N q := by
  sorry

/-- The denominator counts all primes ≤B, including the endpoint. -/
def primeCount (B : ℕ) : ℕ :=
  ((Finset.range (B + 1)).filter Nat.Prime).card

/-- Distinct occurring primes ≤B, not number of visits or sequence indices. -/
noncomputable def occurringPrimeCount (B : ℕ) : ℕ := by
  classical
  exact ((Finset.range (B + 1)).filter
    (fun p => Nat.Prime p ∧ largestOccurs p)).card

/-- §1: the range likely has density zero in the primes (natural, not merely
logarithmic density). The integer cutoff tends to infinity; no parameter varies.
This is stronger than infinitely many omissions and distinct from graph G07. -/
theorem largest_range_has_prime_density_zero :
    Tendsto (fun B : ℕ => (occurringPrimeCount B : ℝ) / (primeCount B : ℝ))
      atTop (𝓝 0) := by
  sorry

/-- Genuine Sylvester recurrence, source's explicit s₀=2 convention.
Nat subtraction is safe by `sylvester_two_le`, proved independently below. -/
def sylvester : ℕ → ℕ
  | 0 => 2
  | n + 1 => 1 + sylvester n * (sylvester n - 1)

theorem sylvester_two_le : ∀ n : ℕ, 2 ≤ sylvester n
  | 0 => by simp [sylvester]
  | n + 1 => by
      rw [sylvester]
      have h := sylvester_two_le n
      have hm : 2 ≤ sylvester n * (sylvester n - 1) := by
        calc
          2 ≤ sylvester n := h
          _ ≤ sylvester n * (sylvester n - 1) :=
            Nat.le_mul_of_pos_right _ (by omega)
      omega

/-- The source's two displayed Sylvester definitions really coincide,
including the empty product n=0. This bridge is proved, not assumed. -/
theorem sylvester_eq_one_add_prod (n : ℕ) :
    sylvester n = 1 + (Finset.range n).prod sylvester := by
  induction n with
  | zero => simp [sylvester]
  | succ n ih =>
      rw [Finset.prod_range_succ, sylvester]
      have hs : sylvester n - 1 = (Finset.range n).prod sylvester := by omega
      rw [hs, Nat.mul_comm]

/-- §2 variant 2: empirical conjecture, at EVERY index including s₀=2.
This is not a theorem about arbitrary Sylvester-like sequences. -/
theorem all_sylvester_numbers_squarefree :
    ∀ n : ℕ, Squarefree (sylvester n) := by
  sorry

#print axioms two_mem_knownPrimes
#print axioms cvCandidate_prime_ne_two
#print axioms largestTerm_prime
#print axioms largestTerm_dvd
#print axioms largestTerm_zero
#print axioms prefix_product
#print axioms sylvester_two_le
#print axioms sylvester_eq_one_add_prod
#print axioms infinitely_many_descents
#print axioms cv_method_eventually_excludes_every_omitted_prime
#print axioms largest_range_has_prime_density_zero
#print axioms all_sylvester_numbers_squarefree

end MullinSecondClaims
