import Sorry.Enumerative.CraigPunClaims

/-!
Heim–Neuhauser: multiplicative exception sets and an effective LC conjecture.

Source: Bernhard Heim and Markus Neuhauser, Inequalities for k-regular
partitions, Research in Number Theory 12, article 3 (2026), full publisher
PDF pp.1–10, https://doi.org/10.1007/s40993-025-00684-0, published online
18 December 2025. The 2025 online date and 2026 volume do not denote competing
versions. Source-local historical/resolved status below is not a later
literature audit. No universal source theorem is proved merely by an admission.

Actual counts are imported unchanged from `CraigPunClaims`: unordered positive
multiset partitions, unrestricted repetitions of allowed parts, no part
divisible by k for k ≥ 2, and one empty partition at zero. The bounded-
multiplicity alternative and odd/distinct descriptions are equinumerosities,
not object identities. No Euler/Glaisher cardinality bridge is proved here.
Products are compared directly, without truncated natural subtraction.

Complete assertion inventory:
* Historical Bessenrodt–Ono Theorem 1.1, p.2: the full ordinary multiplicative
  classification on 1 < a ≤ b. Beckwith–Bessenrodt Theorem 2.1, p.3: all five
  regular parameters 2 ≤ k ≤ 6. Present Theorem 2.2 and Table 1, p.4: all
  k ≥ 2, including every equality, strict reverse inequality, and remaining
  strict success. These are established source theorems, not new conjectures.
  `RegularFailureRow 2` includes the INFINITE row (2,b), b ≥ 2. For k ≥ 10
  both tables are ordinary. The abstract asserts agreement of BOTH ACTUAL
  exception sets iff k ≥ 10; `bo_exception_stabilization_iff` retains its
  converse, not merely the sufficient bound. The ordinary/all-k classification
  and stabilization iff are admitted; restricted and symmetric forms inherit
  those admissions.
* Theorem 2.2's local sentence omits a ≤ b while its tables are sorted; pp.2–3
  supply that domain. The literal unsorted reading would label (k,a,b) =
  (10,6,2) strict success although product and sum counts both equal 22.
  `SortedPair` keeps the intended domain and `heimNeuhauser_bo_unordered`
  uses min/max membership, rather than pretending the tables are symmetric.
* §4 p.7 first says ordinary weak LC iff n ≥ 25 or n even. This LITERAL
  statement is FALSE at 25: p(24) = 1575, p(25) = 1958, p(26) = 2436,
  so p(25)^2 = 3833764 < 3836700 = p(24)p(26), difference −2936.
  `PrintedOrdinaryLCStatement` is a Prop definition only, never an admitted
  theorem. Later p.7 explicitly gives failures as odd 1 ≤ n ≤ 25 and
  N_∞ = 26. `ordinary_logConcavity_exceptions` separately admits this correct
  historical fact; `ordinary_minimal_center_cutoff` derives its least inclusive
  center cutoff 26. Roy's historical ordinary tail is n > 25, NOT n ≥ 25;
  `PartitionLogConcavityChecks.ordinary_logConcave_tail` exposes that tail
  but inherits the ordinary admission. The numeric witness here records exact
  computation, not a new Lean refutation theorem in this module.
* §4 p.7 cites Craig–Pun eventual higher-order inequalities for each fixed k
  and degree, with no degree-uniform threshold. Its reference [7] is the
  Sém. Loth. Comb. 84B,23 (2020) paper; [8] is the distinct Res. Number Theory
  7,5 (2021) paper associated with arXiv:1911.05264v4. Do not merge the two
  bibliography items. Eventuality here reuses the admitted Craig–Pun result.
* The same page cites historical degree-two minima N_2 = 33, N_3 = 58,
  N_4 = 17 and says Dong–Ji proved the k = 2 LC case. These are CENTER
  minima, not Jensen SHIFT minima 32,57,16. Dong–Ji also claimed verification
  for k = 3,4 with details omitted; that provenance does not become a Lean
  proof. The direct grouped minimum statement is admitted and its two-regular
  tail is a projection. The separate `JensenQuadraticBridge` proves the
  degree-two shift/center equivalence; no such bridge is assumed here.
* The sole new unnumbered conjecture, p.7, is `LogConcavityStabilization`:
  for EVERY k ≥ 30, the LEAST inclusive positive-center cutoff is 26.
  Its direct theorem is admitted. It refines Craig–Pun's unspecified eventual
  fixed-degree stability by an effective degree-two k bound; it is not a
  cubic or all-degree statement and does not assert 30 is sharp in k.
* The p.7 conditional Corollary keeps that conjecture as an EXPLICIT hypothesis:
  for k ≥ 30, positive-center exceptions equal ordinary ones, hence exactly
  odd 1..25. Below 26 all three neighbouring sizes are < k, so the proved
  below-k count equality applies; at ≥ 26 use the hypothesized global regular
  tail and ordinary tail. These checked derivations depend on the ordinary
  admission, not on using the admitted conjecture without a hypothesis.
* Tables 2–3, pp.8–9, publish all dots for 2 ≤ k ≤ 35, 1 ≤ n ≤ 45.
  `ReportedLCFailureRow` retains every column and `ReportedLCWindowStatement`
  links it to actual counts on precisely that FINITE domain. The text reports
  a larger search 2 ≤ k ≤ 100, 1 ≤ n ≤ 1000 but supplies no executable/data.
  Its k = 3 prose gives odd 1..57 failures within that search;
  `ReportedThreeRegularWindowStatement` keeps the 1..1000 window. These are
  proposition definitions only, neither admitted true statements nor global
  exception classifications. Independent exact computation agreed on the
  published window, which does not prove the all-k infinite conjecture.

No additional explicit questions occur in the inspected publisher version.
Contextual references to coloured, plane, rank-residue, spt or A-partitions
are not enough to reconstruct new parameterized conjectures.

Next obligations: prove the infinite tail simultaneously for k ≥ 30; p25
failure and the already proved below-k equality then give leastness. A
finite window cannot supply that tail. For the established multiplicative
classification, p.3 gives n*p_k(n) = Σ_(ℓ=1)^n g_k(ℓ)*p_k(n−ℓ), with
g_k(m) = σ(m)−k*σ(m/k) and σ zero at nonintegral arguments. This recurrence
must first be bridged to actual cardinalities. The pp.4–7 proof uses a bounded-
multiplicity injection filled with ones, g_k(n) ≤ n*(1+ln n), the lower bound
p_k(n) > 2^(sqrt(2n/3+9/4)−7/2), and induction reduced to finite bases:
k > 3 uses A = 2,B = 10,
N0 = 2938; k = 2 uses 3,22,3662; k = 3 uses 2,17,3776. Its PARI/GP base
checks are reported without certificates. Formalize/certify them or give a
combinatorial replacement; do not call finite-table agreement a proof.
All theorems here depend directly or transitively on admissions. These docs
make no independent compiler or axiom-audit claim.
-/

set_option autoImplicit false

namespace Sorry.Enumerative.HeimNeuhauserClaims

open CraigPunClaims

/-- Sections 1–2 consider the sorted domain 1<a≤b, excluding a=1. -/
def SortedPair (a b : ℕ) : Prop := 2 ≤ a ∧ a ≤ b

/-- Theorem 1.1, p.2, equality set E∞. -/
def OrdinaryEqualityRow (a b : ℕ) : Prop :=
  (a, b) ∈ ({(2, 6), (2, 7), (3, 4)} : Finset (ℕ × ℕ))

/-- Theorem 1.1, p.2, strict reverse-inequality set F∞. -/
def OrdinaryFailureRow (a b : ℕ) : Prop :=
  (a, b) ∈ ({(2, 2), (2, 3), (2, 4), (2, 5), (3, 3), (3, 5)} : Finset (ℕ × ℕ))

/-- Complete Table 1 equality rows, p.4. Only k≥2 is used.
For k≥10 the source identifies E_k with E∞; k=0,1 are not extended claims. -/
def RegularEqualityRow (k a b : ℕ) : Prop :=
  match k with
  | 2 => (a, b) ∈ ({(3, 3), (3, 5), (3, 6), (3, 7), (3, 8),
      (4, 15), (4, 16), (4, 17), (5, 6), (5, 7), (5, 8)} : Finset (ℕ × ℕ))
  | 3 => (a, b) ∈ ({(2, 2), (3, 10)} : Finset (ℕ × ℕ))
  | 4 => (a, b) ∈ ({(2, 2), (2, 3), (2, 5), (3, 3), (3, 4), (4, 4)} : Finset (ℕ × ℕ))
  | 5 => (a, b) ∈ ({(2, 3), (2, 4)} : Finset (ℕ × ℕ))
  | 6 => (a, b) ∈ ({(2, 4), (2, 5), (2, 6)} : Finset (ℕ × ℕ))
  | 7 => (a, b) ∈ ({(2, 5), (2, 7), (3, 5)} : Finset (ℕ × ℕ))
  | 8 => (a, b) ∈ ({(3, 4), (3, 5)} : Finset (ℕ × ℕ))
  | 9 => (a, b) ∈ ({(2, 6), (3, 4)} : Finset (ℕ × ℕ))
  | _ => 10 ≤ k ∧ OrdinaryEqualityRow a b

/-- Complete Table 1 strict failure rows, p.4. The k=2 row is INFINITE:
every (2,b), b≥2, fails. The remaining pairs are not silently omitted. -/
def RegularFailureRow (k a b : ℕ) : Prop :=
  match k with
  | 2 => (a = 2 ∧ 2 ≤ b) ∨
      (a, b) ∈ ({(3, 4), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8),
        (4, 9), (4, 10), (4, 11), (4, 12), (4, 13), (4, 14), (5, 5)} : Finset (ℕ × ℕ))
  | 3 => (a, b) ∈ ({(2, 3), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7),
      (3, 8), (3, 9), (3, 11), (3, 13)} : Finset (ℕ × ℕ))
  | 4 => (a, b) = (2, 4)
  | 5 => (a, b) ∈ ({(2, 2), (2, 5), (3, 3), (3, 5)} : Finset (ℕ × ℕ))
  | 6 => (a, b) ∈ ({(2, 2), (2, 3), (3, 3)} : Finset (ℕ × ℕ))
  | 7 => (a, b) ∈ ({(2, 2), (2, 3), (2, 4), (3, 3)} : Finset (ℕ × ℕ))
  | 8 => (a, b) ∈ ({(2, 2), (2, 3), (2, 4), (2, 5), (3, 3)} : Finset (ℕ × ℕ))
  | 9 => OrdinaryFailureRow a b
  | _ => 10 ≤ k ∧ OrdinaryFailureRow a b

/-- A complete three-way classification: equality iff E, reverse strict iff F,
and forward strict iff neither E nor F. Products are natural counts; no
truncated subtraction is used to erase signs. This schema is instantiated
ONLY at the specified ordinary and regular counts in source statements. -/
def CompleteBOClassification (c : ℕ → ℕ) (E F : ℕ → ℕ → Prop) : Prop :=
  ∀ a b : ℕ, SortedPair a b →
    (c a * c b = c (a + b) ↔ E a b) ∧
    (c a * c b < c (a + b) ↔ F a b) ∧
    (c (a + b) < c a * c b ↔ ¬ E a b ∧ ¬ F a b)

/-- Historical/resolved Bessenrodt–Ono 2016, Theorem 1.1 on p.2. -/
def BessenrodtOnoStatement : Prop :=
  CompleteBOClassification p OrdinaryEqualityRow OrdinaryFailureRow

/-- Historical/resolved Beckwith–Bessenrodt 2016, Theorem 2.1 on p.3;
all five parameters, all equality, strict-failure and remaining strict clauses. -/
def BeckwithBessenrodtStatement : Prop :=
  ∀ k : ℕ, 2 ≤ k → k ≤ 6 →
    CompleteBOClassification (kRegularCount k) (RegularEqualityRow k) (RegularFailureRow k)

/-- Present Theorem 2.2, p.4. Sorted-domain reading is inherited from pp.2–3.
The printed theorem drops a≤b although its exception sets are sorted. The
unordered theorem below normalizes with min/max instead of falsely treating
(6,2) as a strict-success pair. -/
def HeimNeuhauserBOStatement : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    CompleteBOClassification (kRegularCount k) (RegularEqualityRow k) (RegularFailureRow k)

/-- A known source theorem, admitted here; NOT a new conjecture. -/
theorem bessenrodtOno_historical : BessenrodtOnoStatement := by
  sorry

/-- Present paper's established theorem; admission is not a Lean proof. -/
theorem heimNeuhauser_bo_classification : HeimNeuhauserBOStatement := by
  sorry

/-- Historical Theorem 2.1 is a restriction of the present all-k statement.
This checked specialization transitively depends on its admission. -/
theorem beckwithBessenrodt_historical : BeckwithBessenrodtStatement := by
  intro k hk _
  exact heimNeuhauser_bo_classification k hk

/-- Symmetric form of Theorem 2.2; both a,b≥2, with sorted-table membership.
No false nonsymmetric literal extension of Table 1 is asserted. -/
theorem heimNeuhauser_bo_unordered (k a b : ℕ) (hk : 2 ≤ k)
    (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (kRegularCount k a * kRegularCount k b = kRegularCount k (a + b) ↔
      RegularEqualityRow k (min a b) (max a b)) ∧
    (kRegularCount k a * kRegularCount k b < kRegularCount k (a + b) ↔
      RegularFailureRow k (min a b) (max a b)) ∧
    (kRegularCount k (a + b) < kRegularCount k a * kRegularCount k b ↔
      ¬ RegularEqualityRow k (min a b) (max a b) ∧
      ¬ RegularFailureRow k (min a b) (max a b)) := by
  have hp : kRegularCount k (min a b) * kRegularCount k (max a b) =
      kRegularCount k a * kRegularCount k b := by
    rcases le_total a b with h | h
    · simp [min_eq_left h, max_eq_right h]
    · simp [min_eq_right h, max_eq_left h, Nat.mul_comm]
  have h := heimNeuhauser_bo_classification k hk (min a b) (max a b)
    ⟨le_min ha hb, min_le_max⟩
  simpa only [hp, min_add_max] using h

/-- Equality of ACTUAL sorted exception sets, not equality of arbitrary tables. -/
def BOExceptionSetsAgree (k : ℕ) : Prop :=
  ∀ a b : ℕ, SortedPair a b →
    (kRegularCount k a * kRegularCount k b = kRegularCount k (a + b) ↔
      p a * p b = p (a + b)) ∧
    (kRegularCount k a * kRegularCount k b < kRegularCount k (a + b) ↔
      p a * p b < p (a + b))

/-- Abstract p.1: E_k=E∞ AND F_k=F∞ iff k≥10, for k≥2.
The converse (excluding every 2≤k≤9) is retained, not just sufficiency. -/
theorem bo_exception_stabilization_iff (k : ℕ) (hk : 2 ≤ k) :
    BOExceptionSetsAgree k ↔ 10 ≤ k := by
  sorry

/-- The positive-center exception set stated later on p.7: all odd 1≤n≤25. -/
def OrdinaryLCFailure (n : ℕ) : Prop := 0 < n ∧ n ≤ 25 ∧ Odd n

/-- LITERAL earlier p.7 wording, including the erroneous n≥25 endpoint.
This proposition is NOT asserted as a theorem and has no sorry proof.
Exact values p(24)=1575, p(25)=1958, p(26)=2436 give
p(25)^2 - p(24)*p(26) = -2936; the module comment records the witness. -/
def PrintedOrdinaryLCStatement : Prop :=
  ∀ n : ℕ, 0 < n → (WeakLogConcaveAt p n ↔ 25 ≤ n ∨ Even n)

/-- CORRECTED interpretation, independently distinguished from the false
printed iff: the later explicit exception set on p.7. Known historical fact;
its analytic proof is not transcribed. -/
theorem ordinary_logConcavity_exceptions (n : ℕ) (hn : 0 < n) :
    ¬ WeakLogConcaveAt p n ↔ OrdinaryLCFailure n := by
  sorry

/-- Least inclusive positive-center cutoff, not a last observed finite failure. -/
theorem ordinary_minimal_center_cutoff :
    IsLeastCenterCutoff (WeakLogConcaveAt p) 26 := by
  constructor
  · intro n hn
    by_contra hf
    have h := (ordinary_logConcavity_exceptions n (by omega)).mp hf
    rcases h with ⟨_, h, _⟩
    omega
  · intro M hM
    by_contra h
    have hf : ¬ WeakLogConcaveAt p 25 :=
      (ordinary_logConcavity_exceptions 25 (by decide)).mpr (by
        norm_num [OrdinaryLCFailure])
    exact hf (hM 25 (by omega))

/-- Historical Craig–Pun degree-two numbers cited p.7 for 2≤k≤4.
These are inclusive CENTER minima (33,58,17), not Jensen shifts (32,57,16).
This overlaps the degree-two Craig–Pun table for k=2,3,4, but no
Euler cardinality or discriminant bridge is invoked by this declaration. -/
def HistoricalCraigPunDegreeTwo : Prop :=
  IsLeastCenterCutoff (WeakLogConcaveAt (kRegularCount 2)) 33 ∧
  IsLeastCenterCutoff (WeakLogConcaveAt (kRegularCount 3)) 58 ∧
  IsLeastCenterCutoff (WeakLogConcaveAt (kRegularCount 4)) 17

/-- Historical conjectural numbers, not new discoveries; later Dong–Ji
resolution is recorded separately. This direct count formulation is admitted. -/
theorem craigPun_degreeTwo_historical : HistoricalCraigPunDegreeTwo := by
  sorry

/-- Historical general higher-order eventuality on p.7, from reference [7].
This is only a specialization/reuse of the Craig–Pun statement:
threshold may depend on BOTH k and degree, roots may have multiplicity. -/
theorem craigPun_higherOrder_historical (k d : ℕ) (hk : 2 ≤ k) (hd : 1 ≤ d) :
    ∃ N : ℕ, 0 < N ∧ JensenTail (kRegularCount k) d N :=
  kregular_jensen_eventual k d hk hd

/-- Dong–Ji's resolved k=2 LC conjecture, cited p.7. Actual no-even-part count,
not definitional identification with distinct-part objects. A direct count
formulation follows here from the admitted historical minimum statement. -/
theorem dongJi_two_regular_historical :
    CenterTail (WeakLogConcaveAt (kRegularCount 2)) 33 :=
  craigPun_degreeTwo_historical.1.1

/-- Unnumbered Conjecture, p.7. For EVERY k≥30, the LEAST inclusive center
cutoff is exactly N∞=26: global validity AND failure excluding all smaller
cutoffs. No uniform-in-degree or cubic claim is added. -/
def LogConcavityStabilization : Prop :=
  ∀ k : ℕ, 30 ≤ k → IsLeastCenterCutoff (WeakLogConcaveAt (kRegularCount k)) 26

/-- The source's new conjecture. Admitted, not proved by finite testing. -/
theorem logConcavity_stabilization_conjecture : LogConcavityStabilization := by
  sorry

/-- Literal mathematical content of the conditional Corollary, p.7.
Exceptions are positive centers where the WEAK inequality fails strictly. -/
def CorollaryExceptionStatement : Prop :=
  ∀ k : ℕ, 30 ≤ k → ∀ n : ℕ, 0 < n →
    (¬ WeakLogConcaveAt (kRegularCount k) n ↔ ¬ WeakLogConcaveAt p n)

/-- Checked derivation of the conditional corollary: below 26 use equality
of actual counts (all three neighbors <k), above use the hypothesized global
tail and known ordinary tail. Depends on the corrected ordinary admission,
NOT on the admitted conjecture: that conjecture is an explicit hypothesis. -/
theorem corollary_exception_sets (hconj : LogConcavityStabilization) :
    CorollaryExceptionStatement := by
  intro k hk n hn
  by_cases hsmall : n < 26
  · have he : WeakLogConcaveAt (kRegularCount k) n ↔ WeakLogConcaveAt p n := by
      unfold WeakLogConcaveAt
      rw [kRegularCount_eq_p_of_lt k (n - 1) (by omega),
        kRegularCount_eq_p_of_lt k (n + 1) (by omega),
        kRegularCount_eq_p_of_lt k n (by omega)]
    exact not_congr he
  · have hreg : WeakLogConcaveAt (kRegularCount k) n := (hconj k hk).1 n (by omega)
    have hord : WeakLogConcaveAt p n := ordinary_minimal_center_cutoff.1 n (by omega)
    simp only [hreg, hord]

/-- Explicit finite exception list version of the same conditional corollary. -/
theorem corollary_explicit_exception_set (hconj : LogConcavityStabilization)
    (k n : ℕ) (hk : 30 ≤ k) (hn : 0 < n) :
    ¬ WeakLogConcaveAt (kRegularCount k) n ↔ OrdinaryLCFailure n :=
  (corollary_exception_sets hconj k hk n hn).trans (ordinary_logConcavity_exceptions n hn)

/-- Exact printed dots in Tables 2–3, pp.8–9. This is a FINITE data row,
not a conjectural global exception set or a minimum-cutoff definition.
The source tables are restricted to 2≤k≤35 and 1≤n≤45. -/
def ReportedLCFailureRow (k n : ℕ) : Prop :=
  match k with
  | 2 => n ∈ ({2, 4, 8, 11, 13, 14, 16, 17, 19, 20, 23, 26, 29, 32} : Finset ℕ)
  | 3 => n ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45} : Finset ℕ)
  | 4 => n ∈ ({1, 4, 8, 11, 13, 16} : Finset ℕ)
  | 5 => n ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41} : Finset ℕ)
  | 6 => n ∈ ({1, 3, 5, 7, 9, 11} : Finset ℕ)
  | 7 => n ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35} : Finset ℕ)
  | 8 => n ∈ ({1, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ)
  | 9 => n ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33} : Finset ℕ)
  | 10 => n ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19} : Finset ℕ)
  | 11 => n ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31} : Finset ℕ)
  | 12 => n ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21} : Finset ℕ)
  | 13 => n ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31} : Finset ℕ)
  | 14 => n ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 23} : Finset ℕ)
  | 15 => n ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29} : Finset ℕ)
  | 16 => n ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25} : Finset ℕ)
  | 17 => n ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29} : Finset ℕ)
  | 18 => n ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25} : Finset ℕ)
  | 19 => n ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29} : Finset ℕ)
  | 20 => n ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25} : Finset ℕ)
  | 21 => n ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29} : Finset ℕ)
  | 22 => n ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25} : Finset ℕ)
  | 23 => n ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 29} : Finset ℕ)
  | 24 => n ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25} : Finset ℕ)
  | 25 => n ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25} : Finset ℕ)
  | 26 => n ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25} : Finset ℕ)
  | 27 => n ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27} : Finset ℕ)
  | 28 => n ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25} : Finset ℕ)
  | 29 => n ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 29} : Finset ℕ)
  | 30 => n ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25} : Finset ℕ)
  | 31 => n ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25} : Finset ℕ)
  | 32 => n ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25} : Finset ℕ)
  | 33 => n ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25} : Finset ℕ)
  | 34 => n ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25} : Finset ℕ)
  | 35 => n ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25} : Finset ℕ)
  | _ => False

/-- Complete bounded table statement, with exact source domains.
Statement-only evidence of the authors' computation, NOT a proved theorem. -/
def ReportedLCWindowStatement : Prop :=
  ∀ k : ℕ, 2 ≤ k → k ≤ 35 → ∀ n : ℕ, 0 < n → n ≤ 45 →
    (¬ WeakLogConcaveAt (kRegularCount k) n ↔ ReportedLCFailureRow k n)

/-- Additional prose on p.7 for k=3, within the reported executed search
1≤n≤1000: all odd indices 1≤n≤57 fail. This bounded observation is not
silently strengthened to a global classification. -/
def ReportedThreeRegularWindowStatement : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 1000 →
    (¬ WeakLogConcaveAt (kRegularCount 3) n ↔ n ≤ 57 ∧ Odd n)

-- Full transitive axiom audit: EVERY local named declaration, including
-- data predicates and statement-only definitions, is explicitly inspected.
#print axioms SortedPair
#print axioms OrdinaryEqualityRow
#print axioms OrdinaryFailureRow
#print axioms RegularEqualityRow
#print axioms RegularFailureRow
#print axioms CompleteBOClassification
#print axioms BessenrodtOnoStatement
#print axioms BeckwithBessenrodtStatement
#print axioms HeimNeuhauserBOStatement
#print axioms bessenrodtOno_historical
#print axioms heimNeuhauser_bo_classification
#print axioms beckwithBessenrodt_historical
#print axioms heimNeuhauser_bo_unordered
#print axioms BOExceptionSetsAgree
#print axioms bo_exception_stabilization_iff
#print axioms OrdinaryLCFailure
#print axioms PrintedOrdinaryLCStatement
#print axioms ordinary_logConcavity_exceptions
#print axioms ordinary_minimal_center_cutoff
#print axioms HistoricalCraigPunDegreeTwo
#print axioms craigPun_degreeTwo_historical
#print axioms craigPun_higherOrder_historical
#print axioms dongJi_two_regular_historical
#print axioms LogConcavityStabilization
#print axioms logConcavity_stabilization_conjecture
#print axioms CorollaryExceptionStatement
#print axioms corollary_exception_sets
#print axioms corollary_explicit_exception_set
#print axioms ReportedLCFailureRow
#print axioms ReportedLCWindowStatement
#print axioms ReportedThreeRegularWindowStatement

end Sorry.Enumerative.HeimNeuhauserClaims
