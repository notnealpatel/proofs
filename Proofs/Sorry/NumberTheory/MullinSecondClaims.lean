import Sorry.NumberTheory.EuclidMullinGraphClaims
import Mathlib.Computability.RE

/-!
# Booker's second-sequence questions and finite CV certificates

Primary source: Andrew R. Booker, *On Mullin's second sequence of primes*,
arXiv:1107.3318v2; journal DOI 10.1515/integers-2012-0034. Source anchors are the
Introduction and its monotonicity footnote, §2 variants, and §3's original
Cox--van der Poorten (CV) parity method. The complete available v2 TeX was inventoried;
no journal/version comparison, independent reading of cited historical papers, or
later-literature status survey is claimed. The four admitted assertions below are
source-era questions/expectations, not completed proofs.

## Actual orbit and modalities

`largestTerm n` is source `P_(n+1)`, OEIS A000946: the largest prime factor of one
plus the product of preceding labels. It reuses `rightmostNode` from `EuclidMullinGraphClaims`, whose
index zero is the empty prefix product `1`, rather than introducing an unconstrained
sequence. `prefix_product`, `largestTerm_prime`, `largestTerm_dvd`, and
`largestTerm_zero` prove the exact product/index/prime bridge. The maximum is the
finite prime-factor supremum and positivity keeps its argument above `1`.

The footnote asks about infinitely many strict descents; the known single descent
`P₉ > P₁₀` refutes monotonicity but does not prove that assertion. The density target
counts distinct primes in the actual infinite range, relative to **all primes** up
to the inclusive cutoff, not visits, integer density, prefix density, or node-residue
equidistribution. Small-cutoff totalized real division is irrelevant to the limit.
`firstMembershipIsRecursive` and `secondMembershipIsRecursive` are genuine
`ComputablePred` propositions, not asserted answers to the source's polarity-free
questions. Computing successive terms alone does not decide nonmembership in their
infinite ranges. None of this settles the ordinary finite-seed/path ambiguity in
`EuclidMullin`, or turns union-of-graph-path coverage into one covering path.

## What a CV certificate represents, and what remains unpaid

At a computed prefix of length `N ≥ 1`, the columns `cvCandidates N q` are precisely
primes `≤ q` absent from the prefix. `two_mem_knownPrimes` and
`cvCandidate_prime_ne_two` prove denominators are odd. The `-4` row has product `-1`;
each known odd prime `p` supplies the fundamental-discriminant row `p` if `p ≡ 1 mod 4`,
otherwise `-p`, with product `1`. There is no fundamental discriminant of absolute
value `2`, so that row is omitted. The integer entries are actual `jacobiSym` values;
on these odd prime denominators they agree with the source's Kronecker values.
Boolean exponents are factorization parities, with irrelevant noncandidate coordinates
ignored. Products of known-prime rows add no independent constraints.

At a hypothetical future occurrence of `q`, every factor prime is `≤ q` because `q`
is the **largest** factor, and no known prime can divide a successor of a prefix
containing it. Factorization exponents reduced modulo two should therefore give a
satisfying assignment. Making this argument formal requires character/discriminant
identities, equivalence with the source's linear system over `𝔽₂`, and exclusion
soundness against the actual orbit. These are not proved by the definitions.

`cvExclusionCertificate` is absence from a finite prefix plus inconsistency of this
finite system, not nonmembership by definition. Its bounded Boolean test is exhaustible,
but finite computability and orbit computability still need Lean proofs. The admission
asserts **eventual** certificates for every omitted prime. Soundness, computability,
and this termination assertion are distinct obligations; only after establishing the
first two can termination be used with positive occurrence search to derive recursive
membership. Never use admitted termination to prove certificate soundness, or replace
original CV by Booker's later generalized modulo-`P_i` procedure in Theorem 2.

## Sylvester variant and resolved or unencoded source clauses

The Sylvester recurrence follows the explicit `s₀ = 2` despite a source introductory
display indexed from one. `sylvester_two_le` makes subtraction safe and
`sylvester_eq_one_add_prod` proves the exact prefix formula, including the empty case.
Universal squarefreeness remains admitted. `SylvesterSupport` proves the actual all-
prime-factor set/product bridge **conditional** on the relevant squarefree prefix;
it does not select the largest factor. Sylvester and largest-factor labels diverge at
index `4`: `s₄ = 1807 = 13 * 139`, while the largest label is `139`.

The following source results are not new open conjectures or proofs supplied here:

* Theorem 1 resolves infinitely many omissions. For increasing omitted primes `Q_n`,
  it gives `limsup log Q_(n+1) / log(Q₁⋯Q_n) ≤ 1/(4√e-1)`, with the proof's bound
  `Q_(r+1) ≪_ε (Q₁⋯Q_r)^(1/(4√e-1)+ε)` (also the empty-product start `r = 0`).
  Under GRH for quadratic Dirichlet L-functions the source instead obtains
  `Q_(n+1) = O(log²(Q₁⋯Q_n))` and an omitted-prime count `≫ √x/log x` for large `x`.
  Ordered omitted-prime objects, hypotheses, and these quantitative clauses are not
  encoded merely by stating that infinitely many primes are missing.
* Theorem 2 assumes **nonrecursive** second-sequence membership to obtain logarithmic
  prime density zero (the reciprocal-sum ratio over occurring/all primes). Its proof
  also bounds upper natural prime density by `∏_i (1 - 1/P_i)`, hence by `0.277056`
  from the table. This neither proves the admitted unconditional natural-density-zero
  claim nor asserts existence of natural density.
* §2 reports Odoni's zero-density theorem for Sylvester prime divisors. Transferring
  a precise density to the all-factor variant still requires the conditional support
  bridge and the relevant squarefreeness assumptions; “likely very thin” is not a
  specified density theorem. Pomerance's least-unused-prime divisor-of-`d+1` variant
  is reported to cover every prime and follow prime order from source index `5`;
  it is neither Chua nor this largest-factor orbit.
* Selfridge's **minus-one** largest-factor sequence starts at `3`; the source extends
  Theorem 1, including its quantitative omission bound, after proof modifications.
  It is a separate unencoded object, not a claim about the plus-one recurrence here.

All support theorems in this file have completed proof bodies; existing focused Lean
4.33.0-rc1 checks found them transitively free of `sorryAx`, while the four assertions
remain admitted. Finite parity checks for a few targets are not Lean proofs of
soundness or universal termination; finite squarefree terms or a descent are not
proofs of the respective universal or infinitude claims. In-file axiom commands allow
the dependency boundary to be inspected again.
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
No change is made to the existential finite-seed path interpretation in `EuclidMullin`. -/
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
This is stronger than infinitely many omissions and distinct from node-residue
equidistribution on the rightmost graph branch. -/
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
