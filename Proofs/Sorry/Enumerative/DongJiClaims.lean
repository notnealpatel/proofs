import Mathlib

/-!
Dong–Ji's quartic-invariant conjectures for actual distinct partitions.

Source: Janet J. W. Dong and Kathy Q. Ji, Higher Order Turán Inequalities for
the Distinct Partition Function, https://arxiv.org/abs/2303.05243v1,
9 March 2023. Locators are paper.tex: definitions 131–139, invariants
1183–1189, final unlabelled conjecture 1193–1200 (clauses 1196–1198).
The associated J. Number Theory 260 (2024), 71–102 text was not inspected;
source-local status here is not a claim about all subsequent literature.

`q n` is the cardinality of unordered positive-part partitions of total n
with `parts.Nodup`, not partitions of length n, q-ary partitions, or a freely
chosen recurrence sequence. The empty partition gives q(0) = 1. The exact
`Nat.Partition.distincts` bridge, nonemptiness, positivity and zero/one values
are proved without using the three admitted tails. Euler equinumerosity with
odd-part partitions allows repetitions of odd parts and is not equality of
object classes; `kRegularCount 2 n = q n` still needs a cardinality proof.
The source's size-nine list mistakenly contains (5,3) and (5,2,1), of size
eight; the missing size-nine entries are (5,4) and (5,3,1). Definitions, not
that erroneous list, determine q.

The final conjecture asserts THREE separate strict, inclusive tails:
A_q(n) > 0 for n ≥ 230, B_q(n) > 0 for n ≥ 272, I_q(n) > 0 for n ≥ 267.
The declarations below are admitted, not proved, and assert no minimality.
The five arguments are exactly q(n−1),q(n),q(n+1),q(n+2),q(n+3), with no
binomial rescaling. Counts are cast to ℤ before polynomial subtraction;
I = A³ − 27 B². The first A window starts at q(229). These invariants are
not the earlier analytic A(n) = M(n−1)M(n+1)/M(n)^2 or Bessel I_1.
A common threshold 272 would lose two printed ranges. Exact finite checks
support the conjectures only within their executed windows, not all n.

Complete remaining source-assertion inventory and status:
* §1 lines 127–129: Chen's ordinary cubic weak inequality at centers n ≥ 95
  is reported proved by Chen–Jia–Wang. For each degree d ≥ 4 the ordinary
  order-d conjecture is reported proved by Griffin–Ono–Rolen–Zagier (GORZ):
  ∃ positive N(d), ∀ centers n ≥ N(d), J_p^(d,n−1) is hyperbolic. The bound
  depends on d. These are historical, not new open conjectures. The recovered
  statements in `CraigPunClaims` are admitted or depend on admissions.
* `cp-1`, lines 141–146, is the historical Craig–Pun conjunction: weak LC
  for q at every center n ≥ 33 and the displayed weak CUBIC Turán inequality
  at n ≥ 121. “Higher order” here does not quantify over every degree.
  Dong–Ji provide an analytic proof in §5, lines 1047–1171; their finite
  checks 33..1365 and 121..1365 are asserted without certificates. No
  leastness is part of cp-1. With Q(n) = q(n−1)q(n+1)/q(n)^2, positivity
  gives LC iff Q ≤ 1 and the cubic difference equals
  q(n)^2*q(n+1)^2 * (4(1−Q(n))(1−Q(n+1))−(1−Q(n)Q(n+1))^2).
  This normalized route still needs its exact algebraic equivalence.
* §6 lines 1174–1181: p_k counts partitions with no part divisible by k.
  The historical MINIMAL inclusive LC centers for k = 3,4,5 are 58,17,42;
  cubic centers are 185,64,137. Authors say they could verify them by similar
  arguments but omit details, including predecessor-failure certificates.
  `CraigPunClaims` retains all six direct admissions; the supplied index
  shifts alone do not prove them. Jensen shifts are these centers minus one.
* Line 1181 asks for a unified way to determine N_k and M_k in terms of k.
  Conventionally k ≥ 2, but “unified method” is not specified as a formal
  output. No all-k formula or k-independent bound is supplied; choosing
  arbitrary cutoff functions existentially would not answer the prompt.
  The authors' stated method limitation must not erase their small-k
  verification claim or turn into a mathematical impossibility theorem.
* Lines 1183–1191 report Chen's eventual quartic-invariant conjectures for
  both ordinary p and spt. For p the source broadly reports resolution by
  Banerjee and Jia–Wang and explicitly prints B_p(n) > 0 for n ≥ 221 and
  A_p(n) > 0 for n ≥ 185, with no leastness. It does not restate the whole
  original invariant family or an I_p threshold. Missing an I display is
  not evidence of a remaining open I_p case. For spt it gives neither an
  internal definition nor a resolution. Recover Chen's exact original
  inequalities and the spt definition/domain from the cited primary before
  making theorem types; do not infer all A/B/I positivity or copy q thresholds.

Continuation: connect an exact distinct-part coefficient/count algorithm to
`q`, certify finite bases, then establish rigorous infinite analytic bounds.
For proof reproduction, check each neighbour's threshold: central ν(n) ≥ 26
or ≥ 43 alone does not automatically justify estimates at neighbouring n.
The isolated goal ν ≥ 38 is followed by a proof/theorem using ≥ 43. With
ν(n) = π√(24n+1)/(6√2), the printed ν(1365) = 67 is not exact; use the
integer cutoff inequality ν(n) ≥ 67 iff n ≥ 1365 instead. Equation labels
`defi-I-e` and `bound-R` are reused, so cite section as well as label.
These are proof obligations, not extra conjectures. No analytic proof or
independent compiler/axiom audit is supplied by these documentation comments.
-/

set_option autoImplicit false

namespace Sorry.Enumerative.DongJiClaims

/-- Actual unordered, unlabelled partitions of the integer `n` into distinct
positive parts. `Nat.Partition` uses a multiset with sum `n`, not a list of
length `n`. `Nodup` forbids repeated equal parts. The empty partition is allowed. -/
abbrev DistinctPartitions (n : ℕ) := {p : Nat.Partition n // p.parts.Nodup}

noncomputable instance distinctPartitionsFintype (n : ℕ) :
    Fintype (DistinctPartitions n) := by
  classical
  unfold DistinctPartitions
  infer_instance

/-- The source's q(n), not the unrelated q-ary partition family. -/
noncomputable def q (n : ℕ) : ℕ := Fintype.card (DistinctPartitions n)

/-- Exact bridge to mathlib's finite class of distinct-part partitions.
No recurrence or duplicate-bearing enumeration replaces the class count. -/
theorem q_eq_distincts_card (n : ℕ) : q n = (Nat.Partition.distincts n).card := by
  classical
  exact Fintype.card_subtype _

/-- The single-part partition of `n` (empty when `n = 0`) has no repeated parts. -/
theorem distinctPartitions_nonempty (n : ℕ) : Nonempty (DistinctPartitions n) := by
  refine ⟨⟨Nat.Partition.indiscrete n, ?_⟩⟩
  change (Multiset.filter (fun x : ℕ => x ≠ 0) {n}).Nodup
  exact Multiset.Nodup.filter _ (Multiset.nodup_singleton n)

/-- Nonvacuity at every size, including the empty-partition convention at zero. -/
theorem q_pos (n : ℕ) : 0 < q n :=
  Fintype.card_pos_iff.mpr (distinctPartitions_nonempty n)

theorem q_zero : q 0 = 1 := by
  classical
  obtain ⟨u⟩ := distinctPartitions_nonempty 0
  exact Fintype.card_eq_one_iff.mpr ⟨u, fun _ => Subsingleton.elim _ _⟩

theorem q_one : q 1 = 1 := by
  classical
  obtain ⟨u⟩ := distinctPartitions_nonempty 1
  exact Fintype.card_eq_one_iff.mpr ⟨u, fun _ => Subsingleton.elim _ _⟩

/-- Source A, evaluated in ℤ so subtraction is signed. -/
def quarticA (a₀ a₁ a₂ a₃ a₄ : ℤ) : ℤ :=
  a₀ * a₄ - 4 * a₁ * a₃ + 3 * a₂ ^ 2

/-- Source B, with exactly the printed signs and coefficients. -/
def quarticB (a₀ a₁ a₂ a₃ a₄ : ℤ) : ℤ :=
  -a₀ * a₂ * a₄ + a₂ ^ 3 + a₀ * a₃ ^ 2 + a₁ ^ 2 * a₄ - 2 * a₁ * a₂ * a₃

/-- Source I = A³ - 27 B². This is not a claim of positivity by definition. -/
def quarticI (a₀ a₁ a₂ a₃ a₄ : ℤ) : ℤ :=
  quarticA a₀ a₁ a₂ a₃ a₄ ^ 3 - 27 * quarticB a₀ a₁ a₂ a₃ a₄ ^ 2

/-- Substitute (q(n-1), q(n), q(n+1), q(n+2), q(n+3)), in that order.
The only natural subtraction is in the index; every claimed cutoff is ≥ 1. -/
noncomputable def qA (n : ℕ) : ℤ :=
  quarticA (q (n - 1) : ℤ) (q n : ℤ) (q (n + 1) : ℤ)
    (q (n + 2) : ℤ) (q (n + 3) : ℤ)

noncomputable def qB (n : ℕ) : ℤ :=
  quarticB (q (n - 1) : ℤ) (q n : ℤ) (q (n + 1) : ℤ)
    (q (n + 2) : ℤ) (q (n + 3) : ℤ)

noncomputable def qI (n : ℕ) : ℤ :=
  quarticI (q (n - 1) : ℤ) (q n : ℤ) (q (n + 1) : ℤ)
    (q (n + 2) : ℤ) (q (n + 3) : ℤ)

/-- Final conjecture, clause A (source line 1196). Admitted, not proved.
The cutoff is inclusive and the inequality is strict; no leastness is asserted. -/
theorem q_quarticA_pos (n : ℕ) (hn : 230 ≤ n) : 0 < qA n := by
  sorry

/-- Final conjecture, clause B (source line 1197). Admitted, not proved. -/
theorem q_quarticB_pos (n : ℕ) (hn : 272 ≤ n) : 0 < qB n := by
  sorry

/-- Final conjecture, clause I (source line 1198). Admitted, not proved. -/
theorem q_quarticI_pos (n : ℕ) (hn : 267 ≤ n) : 0 < qI n := by
  sorry

-- Full transitive audits, including each admission-free support theorem.
#print axioms q_eq_distincts_card
#print axioms distinctPartitions_nonempty
#print axioms q_pos
#print axioms q_zero
#print axioms q_one
#print axioms q_quarticA_pos
#print axioms q_quarticB_pos
#print axioms q_quarticI_pos

end Sorry.Enumerative.DongJiClaims
