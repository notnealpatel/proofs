import Sorry.Enumerative.DongJiClaims

/-!
Craig–Pun: Jensen cutoffs for actual restricted-partition counts.

Source: William Craig and Anna Pun, A Note on the Higher order Turán
inequalities for k-regular partitions, https://arxiv.org/abs/1911.05264v4,
20 August 2021; main.tex lines 821–898 and PDF pp.1–4. Published citation:
Research in Number Theory 7, article 5 (2021), DOI 10.1007/s40993-020-00228-8.
Only the publisher preview, not its full body, was accessible. The v4
abstract gives cubic Jensen shift 94; the publisher abstract says 95.
The v4 introduction also reports simple roots at 95 and N(3) = 94; these
are not silently merged into a minimum theorem or proof of simple roots.

Objects and conventions:
`p n` counts `Nat.Partition n`; `kRegularCount k n` filters its positive
multiset parts by ¬ k ∣ a. Sizes are totals, not lengths; allowed parts can
repeat. Source claims use k ≥ 2; k = 0,1 are merely total auxiliary definitions.
The multiplicity-at-most-k−1 class is equinumerous, not identical. At k = 2,
odd-part objects and `DongJiClaims.q` distinct-part objects are different;
an Euler/Glaisher count bridge remains unpaid. Independent support proves
restricted-cardinality agreement, the empty value 1, positivity via all ones,
and `kRegularCount k n = p n` when n < k.

Equation (1.1), lines 825–827, is the binomially weighted polynomial
J_a^(d,s)(X) = Σ_(j=0)^d choose(d,j) a(s+j) X^j. `jensen_coeff` includes
vanishing outside support; top-coefficient positivity prevents degree drop
for actual regular counts. `Hyperbolic` tests ALL complex zeros for zero
imaginary part, permits multiplicities, rejects the zero polynomial and
accepts nonzero constants. Looking only at roots over ℝ would be insufficient.
The source's Hermite positive-DEFINITE wording at 839–847 is too strong
for repeated-root hyperbolicity: (X−1)^2 is a counterexample. It is not copied.

`JensenTail` is inclusive in the SHIFT s ≥ N, over natural shifts including
zero. `IsLeastJensenCutoff` asserts the global tail and excludes EVERY smaller
natural cutoff. Positive existence witnesses do not force positive minima:
the degree-one ordinary minimum is 0, though intro N(1) = 1 is sufficient.
Intro N(2) = 25 is likewise not a definition of a minimum. Center predicates
include 0 < n, with genuine signed ℤ differences for the weak cubic; at
center n = s+1, degree-two Jensen hyperbolicity corresponds to weak LC.
Dong–Ji's order-d wording uses Jensen shift n−1, not n. The module
`JensenQuadraticBridge` proves the actual regular degree-two equivalence
without source admissions; the cubic discriminant bridge remains unpaid.

Source assertion inventory (source-local status, not a later-literature audit):
* Historical Chen cubic for ordinary p, line 823: weak inequality at every
  center n ≥ 95, reported proved by Chen–Jia–Wang, no minimum asserted.
  Historical Chen–Jia–Wang order-d conjecture, same paragraph: for each d ≥ 4,
  a positive degree-dependent inclusive SHIFT tail, reported proved by GORZ.
  Sloane's eventual distinct-part LC, line 855, is historical and claimed
  resolved by this source. All three are admitted here.
* Main unnumbered conjecture, lines 859–861: for EACH k ≥ 2 and d ≥ 1,
  a positive N_k(d) gives hyperbolicity at all shifts s ≥ N_k(d). The final
  printed N(d) is interpreted as the bound N_k(d), not a k-uniform threshold.
  Source Corollary 1.2 resolves this existence statement; its Lean proof
  `kregular_jensen_eventual` is still an admission. Ordinary eventuality is
  separately admitted to justify the ordinary minimum used below.
* Remark 1.3, lines 881–891: all twelve conjectured MINIMAL inclusive shifts
  are encoded in `JensenCutoffTable`: for k = 2,3,4,5 respectively, degree 2
  has 32,57,16,41; degree 3 has 120,184,63,136; degree 4 has 266,390,137,294.
  No degree-four row is omitted. `kregular_jensen_minimal_table` is admitted.
* Line 893 suggests fixed-degree eventual stability in k: for each d ≥ 1,
  ∃ K(d), ∀ k ≥ max(2,K(d)), N_k(d) = N(d). The code explicitly normalizes
  BOTH sides to actual least-natural shift minima, not sufficient bounds.
* The same paragraph says for fixed k that N_k(d) will “grow like” N(d),
  specifically suggests eventual boundedness of their real ratio as d → ∞,
  and adds “possibly converges.” The bound C and degree threshold D may
  depend on k. Possible convergence is a separate qualified candidate,
  not a firm assertion; the possible finite limit may depend on k. No
  ratio→1, positive lower bound, rate, or all-k uniformity is attributed.
  “Grow like” beyond that precise consequence and “any conjecture or theorem
  about N(d) ought to have an analog” specify no theorem type and remain
  research heuristics, not additional formalized asymptotics.
* Remark 1.4, lines 896–898, rejects universal Turán assertions for all
  modular eta-quotients and notes eventual nonnegative coefficients and a
  pole at some cusps for the method. It is not an endorsed universal conjecture.
  RH/Jensen equivalences at lines 817,829,905 concern a zeta-derived sequence:
  background motivation, not a new enumerative target. No more source questions
  occur in §2's method/proof; bibliography titles add no inferred assertions.

`ordinaryCutoff` and `regularCutoff` use Nat.find AFTER admitted global
existence. Their leastness proofs are checked uses of Nat.find, but depend
transitively on those admissions. Auxiliary invalid parameters are extended
by zero. `cutoffRatio` uses REAL division; ordinary minima at d = 0,1 can be
zero and totalized division gives zero there. No eventual denominator
positivity is proved; establish it if a non-totalized asymptotic API is wanted.
None of these definitions converts finite last failures into universal minima.

Recovered Dong–Ji assertions preserve its original weak center conventions:
cp-1 has q LC from 33 and cubic from 121, with no minimum claim. Its six
k = 3,4,5 minima are LC centers 58,17,42 and cubic centers 185,64,137.
Dong–Ji supplies a proof of cp-1 and claims verification of the six minima
with details omitted. Here these are DIRECT admissions, not consequences
already proved from Jensen table cells; Euler and cubic bridges are absent.
The center guard makes leastness over natural cutoffs agree with positive
cutoffs. The order-d reindexing and six-clause conjunction have checked
bodies but inherit admissions; they are not independent tail proofs.

Continuation: prove infinite tails and predecessor-failure certificates for
each table cell; use the quadratic bridge and prove cubic/Euler bridges to
replace direct historical admissions by translations. A finite successful
window alone proves neither tail nor leastness. To replace eventuality,
formalize GORZ and Craig–Pun's asymptotic/Hermite arguments, auditing the
printed upper index k rather than d in equation (2.3). This documentation
supplies neither those analytic proofs nor a new compiler/axiom audit.
-/

set_option autoImplicit false

namespace Sorry.Enumerative.CraigPunClaims

open scoped BigOperators

/-- Unordered unlabelled partitions of n with no part divisible by k.
This is NOT the distinct-part object class (even when k = 2). -/
abbrev KRegularPartitions (k n : ℕ) :=
  {p : Nat.Partition n // ∀ a ∈ p.parts, ¬ k ∣ a}

noncomputable instance kRegularPartitionsFintype (k n : ℕ) :
    Fintype (KRegularPartitions k n) := by
  classical
  unfold KRegularPartitions
  infer_instance

/-- Source p_k(n), a finite subtype cardinality, not a recurrence. -/
noncomputable def kRegularCount (k n : ℕ) : ℕ :=
  Fintype.card (KRegularPartitions k n)

/-- Source ordinary p(n). The identical cardinality representation occurs in
Candidates.EulerPentagonalRecurrence; no replacement arbitrary sequence is used. -/
noncomputable def p (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

/-- Exact bridge to mathlib's finite restricted-partition class. -/
theorem kRegularCount_eq_restricted_card (k n : ℕ) :
    kRegularCount k n =
      (by classical exact Nat.Partition.restricted n (fun a => ¬ k ∣ a) :
        Finset (Nat.Partition n)).card := by
  classical
  exact Fintype.card_subtype _

/-- The empty partition qualifies for every k, including the unused k=0,1. -/
theorem kRegularCount_zero (k : ℕ) : kRegularCount k 0 = 1 := by
  classical
  let u : KRegularPartitions k 0 := ⟨Nat.Partition.indiscrete 0, by
    intro a ha
    have hparts := Nat.Partition.partition_zero_parts (Nat.Partition.indiscrete 0)
    rw [hparts] at ha
    simp at ha⟩
  exact Fintype.card_eq_one_iff.mpr ⟨u, fun _ => Subsingleton.elim _ _⟩

/-- Ones are allowed for k≥2, so every intended counting class is inhabited. -/
theorem kRegularPartitions_nonempty (k n : ℕ) (hk : 2 ≤ k) :
    Nonempty (KRegularPartitions k n) := by
  let u : Nat.Partition n := {
    parts := Multiset.replicate n 1
    parts_pos := by
      intro a ha
      have ha1 := (Multiset.mem_replicate.mp ha).2
      simp [ha1]
    parts_sum := by simp }
  refine ⟨⟨u, ?_⟩⟩
  intro a ha
  have ha1 : a = 1 := (Multiset.mem_replicate.mp ha).2
  rw [ha1]
  exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)

theorem kRegularCount_pos (k n : ℕ) (hk : 2 ≤ k) :
    0 < kRegularCount k n :=
  Fintype.card_pos_iff.mpr (kRegularPartitions_nonempty k n hk)

/-- The observation used in Remark 1.3: below k no positive part is divisible
by k. This is an equality of counts via a bijection, not equality of types. -/
theorem kRegularCount_eq_p_of_lt (k n : ℕ) (hn : n < k) :
    kRegularCount k n = p n := by
  classical
  apply Fintype.card_congr
  exact {
    toFun := Subtype.val
    invFun := fun u => ⟨u, fun a ha =>
      Nat.not_dvd_of_pos_of_lt (u.parts_pos ha) ((u.le_of_mem_parts ha).trans_lt hn)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- Equation (1.1): binomial weights, degree parameter d, inclusive j=0,…,d,
shift n, coefficients in ℝ. Source sequences are actual class counts. -/
noncomputable def jensen (a : ℕ → ℕ) (d n : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (d + 1),
    Polynomial.C ((Nat.choose d j : ℝ) * (a (n + j) : ℝ)) * Polynomial.X ^ j

/-- Compiler-checked coefficient audit, including coefficients outside support. -/
theorem jensen_coeff (a : ℕ → ℕ) (d n j : ℕ) :
    (jensen a d n).coeff j =
      if j ≤ d then (Nat.choose d j : ℝ) * (a (n + j) : ℝ) else 0 := by
  classical
  simp only [jensen, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  simp [Finset.mem_range]

/-- The highest displayed coefficient is the actual positive count at n+d;
thus intended k-regular Jensen polynomials are not zero or degree-dropped. -/
theorem kregular_jensen_coeff_top_pos (k d n : ℕ) (hk : 2 ≤ k) :
    0 < (jensen (kRegularCount k) d n).coeff d := by
  rw [jensen_coeff]
  simp only [le_refl, ↓reduceIte, Nat.choose_self, Nat.cast_one, one_mul]
  exact_mod_cast kRegularCount_pos k (n + d) hk

/-- Every complex zero is real; multiplicities are permitted. In contrast to
p.roots over ℝ, this detects nonreal complex zeros. It does NOT require simple
roots. The zero polynomial fails (take z=i); nonzero constants satisfy it.
No exact-degree assumption is silently bundled into hyperbolicity. -/
def Hyperbolic (f : Polynomial ℝ) : Prop :=
  ∀ z : ℂ, Polynomial.aeval z f = 0 → z.im = 0

/-- Inclusive tail in the JENSEN SHIFT, over all natural shifts including 0. -/
def JensenTail (a : ℕ → ℕ) (d N : ℕ) : Prop :=
  ∀ n : ℕ, N ≤ n → Hyperbolic (jensen a d n)

/-- An actual least natural inclusive tail, not a sufficient upper bound. -/
def IsLeastJensenCutoff (a : ℕ → ℕ) (d N : ℕ) : Prop :=
  IsLeast {M : ℕ | JensenTail a d M} N

/-- Positive witness in the main conjecture is compatible with an actual
minimum of 0: moving a true tail right preserves it. -/
theorem jensenTail_mono (a : ℕ → ℕ) (d N M : ℕ)
    (h : JensenTail a d N) (hNM : N ≤ M) : JensenTail a d M := by
  intro n hn
  exact h n (hNM.trans hn)

/-- Weak neighbour inequality at a positive CENTER index. -/
def WeakLogConcaveAt (a : ℕ → ℕ) (n : ℕ) : Prop :=
  0 < n ∧ (a (n - 1) : ℤ) * (a (n + 1) : ℤ) ≤ (a n : ℤ) ^ 2

/-- The displayed cubic, with signed subtraction BEFORE multiplication.
Not a strict inequality and not a universally quantified order-d assertion. -/
def CubicTuranAt (a : ℕ → ℕ) (n : ℕ) : Prop :=
  0 < n ∧
    ((a n : ℤ) * (a (n + 1) : ℤ) - (a (n - 1) : ℤ) * (a (n + 2) : ℤ)) ^ 2 ≤
      4 * ((a n : ℤ) ^ 2 - (a (n - 1) : ℤ) * (a (n + 1) : ℤ)) *
        ((a (n + 1) : ℤ) ^ 2 - (a n : ℤ) * (a (n + 2) : ℤ))

def CenterTail (P : ℕ → Prop) (N : ℕ) : Prop := ∀ n : ℕ, N ≤ n → P n

def IsLeastCenterCutoff (P : ℕ → Prop) (N : ℕ) : Prop :=
  IsLeast {M : ℕ | CenterTail P M} N

/-- Index support only, not an admitted Jensen/discriminant equivalence. -/
theorem weakLogConcaveAt_shift (a : ℕ → ℕ) (s : ℕ) :
    WeakLogConcaveAt a (s + 1) ↔
      (a s : ℤ) * (a (s + 2) : ℤ) ≤ (a (s + 1) : ℤ) ^ 2 := by
  simp [WeakLogConcaveAt, Nat.add_assoc]

theorem cubicTuranAt_shift (a : ℕ → ℕ) (s : ℕ) :
    CubicTuranAt a (s + 1) ↔
      ((a (s + 1) : ℤ) * (a (s + 2) : ℤ) - (a s : ℤ) * (a (s + 3) : ℤ)) ^ 2 ≤
        4 * ((a (s + 1) : ℤ) ^ 2 - (a s : ℤ) * (a (s + 2) : ℤ)) *
          ((a (s + 2) : ℤ) ^ 2 - (a (s + 1) : ℤ) * (a (s + 3) : ℤ)) := by
  simp [CubicTuranAt, Nat.add_assoc]

/-- Historical Chen conjecture (TeX 823, PDF pp.1–2), reported resolved by
Chen–Jia–Wang. Inclusive CENTER n≥95, weak cubic. Admitted here. -/
theorem chen_cubic_historical : CenterTail (CubicTuranAt p) 95 := by
  sorry

/-- Historical Chen–Jia–Wang conjecture, reported resolved by GORZ.
For each d≥4 a positive SHIFT threshold may depend on d. -/
theorem chenJiaWang_jensen_historical (d : ℕ) (hd : 4 ≤ d) :
    ∃ N : ℕ, 0 < N ∧ JensenTail p d N := by
  sorry

/-- Historical Sloane conjecture on the actual distinct-part q, not on
an arbitrary sequence or an assumed object equality with odd-part partitions. -/
theorem sloane_distinct_eventual_historical :
    ∃ N : ℕ, 0 < N ∧ CenterTail (WeakLogConcaveAt DongJiClaims.q) N := by
  sorry

/-- The unnumbered main conjecture, resolved by source Corollary 1.2.
The concluding printed N(d) is read as N_k(d), matching its bound variable.
There is NO threshold uniform in k or d. Admitted here. -/
theorem kregular_jensen_eventual (k d : ℕ) (hk : 2 ≤ k) (hd : 1 ≤ d) :
    ∃ N : ℕ, 0 < N ∧ JensenTail (kRegularCount k) d N := by
  sorry

/-- All twelve entries of Remark 1.3, preserving degree/parameter orientation. -/
def JensenCutoffTable (k d N : ℕ) : Prop :=
  (d = 2 ∧ ((k = 2 ∧ N = 32) ∨ (k = 3 ∧ N = 57) ∨
    (k = 4 ∧ N = 16) ∨ (k = 5 ∧ N = 41))) ∨
  (d = 3 ∧ ((k = 2 ∧ N = 120) ∨ (k = 3 ∧ N = 184) ∨
    (k = 4 ∧ N = 63) ∨ (k = 5 ∧ N = 136))) ∨
  (d = 4 ∧ ((k = 2 ∧ N = 266) ∨ (k = 3 ∧ N = 390) ∨
    (k = 4 ∧ N = 137) ∨ (k = 5 ∧ N = 294)))

/-- Every cell asserts a GLOBAL tail AND excludes ALL smaller natural cutoffs.
A finite search alone cannot prove this theorem. -/
theorem kregular_jensen_minimal_table (k d N : ℕ) (h : JensenCutoffTable k d N) :
    IsLeastJensenCutoff (kRegularCount k) d N := by
  sorry

/-- Ordinary eventuality reported as a theorem of GORZ (TeX 823).
Needed to define actual ordinary minima for the asymptotic questions.
This is an admission of an established result, not a new conjecture. -/
theorem ordinary_jensen_eventual (d : ℕ) (hd : 1 ≤ d) :
    ∃ N : ℕ, JensenTail p d N := by
  sorry

/-- Actual least shift for d≥1, defined only after the existence theorem.
At d=0 the auxiliary extension is 0 and no asymptotic claim uses that value. -/
noncomputable def ordinaryCutoff (d : ℕ) : ℕ := by
  classical
  exact if hd : 1 ≤ d then Nat.find (ordinary_jensen_eventual d hd) else 0

noncomputable def regularCutoff (k d : ℕ) : ℕ := by
  classical
  exact if hk : 2 ≤ k then
    if hd : 1 ≤ d then
      Nat.find (show ∃ N : ℕ, JensenTail (kRegularCount k) d N from
        let ⟨N, _, ht⟩ := kregular_jensen_eventual k d hk hd
        ⟨N, ht⟩)
    else 0
  else 0

/-- Kernel-checked leastness mechanism, but transitively depends on the
admitted ordinary existence theorem. This is not an admission-free proof. -/
theorem ordinaryCutoff_isLeast (d : ℕ) (hd : 1 ≤ d) :
    IsLeastJensenCutoff p d (ordinaryCutoff d) := by
  classical
  simp only [ordinaryCutoff, dif_pos hd]
  exact ⟨Nat.find_spec _, fun _ h => Nat.find_min' _ h⟩

theorem regularCutoff_isLeast (k d : ℕ) (hk : 2 ≤ k) (hd : 1 ≤ d) :
    IsLeastJensenCutoff (kRegularCount k) d (regularCutoff k d) := by
  classical
  simp only [regularCutoff, dif_pos hk, dif_pos hd]
  exact ⟨Nat.find_spec _, fun _ h => Nat.find_min' _ h⟩

/-- Remark 1.3's fixed-degree stabilization suggestion. Ordinary N(d) is
normalized to the same least-natural SHIFT convention as N_k(d).
The sufficient intro values N(1)=1,N(2)=25 are NOT definitions of minima. -/
theorem cutoff_stability_conjecture (d : ℕ) (hd : 1 ≤ d) :
    ∃ K : ℕ, ∀ k : ℕ, 2 ≤ k → K ≤ k → regularCutoff k d = ordinaryCutoff d := by
  sorry

/-- Real (not truncated natural) division. At d=0,1 the denominator can be
zero; ℝ's totalized division gives 0. Only the tail d→∞ is conjectured. -/
noncomputable def cutoffRatio (k d : ℕ) : ℝ :=
  (regularCutoff k d : ℝ) / (ordinaryCutoff d : ℝ)

/-- Precise boundedness suggestion, for each fixed k; C,D may depend on k.
Nonnegative ratios make an upper bound equivalent to absolute boundedness.
No all-k bound, rate, or limiting value is invented. -/
theorem cutoff_ratio_eventually_bounded_conjecture (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, ∃ D : ℕ, ∀ d : ℕ, 1 ≤ d → D ≤ d → cutoffRatio k d ≤ C := by
  sorry

/-- QUALIFIED CANDIDATE, not a firm source assertion: Remark 1.3 says only
“possibly converges”. L may depend on the fixed k. This separate admission
records the precise possible strengthening and its weaker source modality. -/
theorem cutoff_ratio_possible_convergence_candidate (k : ℕ) (hk : 2 ≤ k) :
    ∃ L : ℝ, Filter.Tendsto (cutoffRatio k) Filter.atTop (nhds L) := by
  sorry

/-- Recovered Dong–Ji cp-1, both original weak clauses. The centers 33,121
correspond to Craig–Pun shifts 32,120, but no Euler bridge is assumed here.
Historical/resolved in Dong–Ji; direct faithful formulation admitted here. -/
theorem recovered_dongJi_cp1 :
    CenterTail (WeakLogConcaveAt DongJiClaims.q) 33 ∧
    CenterTail (CubicTuranAt DongJiClaims.q) 121 := by
  sorry

/-- Six recovered Dong–Ji minima split by degree. These three LC minima
are CENTER cutoffs, i.e. Craig–Pun shifts 57,16,41 plus one. -/
theorem recovered_dongJi_logConcavity_minima :
    IsLeastCenterCutoff (WeakLogConcaveAt (kRegularCount 3)) 58 ∧
    IsLeastCenterCutoff (WeakLogConcaveAt (kRegularCount 4)) 17 ∧
    IsLeastCenterCutoff (WeakLogConcaveAt (kRegularCount 5)) 42 := by
  sorry

/-- Cubic CENTER cutoffs: Craig–Pun shifts 184,63,136 plus one.
These are direct admitted statements, not a claimed proved discriminant bridge. -/
theorem recovered_dongJi_cubic_minima :
    IsLeastCenterCutoff (CubicTuranAt (kRegularCount 3)) 185 ∧
    IsLeastCenterCutoff (CubicTuranAt (kRegularCount 4)) 64 ∧
    IsLeastCenterCutoff (CubicTuranAt (kRegularCount 5)) 137 := by
  sorry

/-- Dong–Ji states the same eventual ordinary assertion with CENTER parameter
n and Jensen shift n−1. This checked reindexing preserves its positive witness;
it is transitively admitted through chenJiaWang_jensen_historical. -/
theorem recovered_dongJi_order_d (d : ℕ) (hd : 4 ≤ d) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → Hyperbolic (jensen p d (n - 1)) := by
  obtain ⟨N, hN, htail⟩ := chenJiaWang_jensen_historical d hd
  refine ⟨N + 1, by omega, ?_⟩
  intro n hn
  exact htail (n - 1) (by omega)

/-- Combines all six clauses of Dong–Ji's minimal-cutoff statement.
No new proof of either infinite tail is supplied: both conjuncts are admitted. -/
theorem recovered_dongJi_all_minima :
    (IsLeastCenterCutoff (WeakLogConcaveAt (kRegularCount 3)) 58 ∧
     IsLeastCenterCutoff (WeakLogConcaveAt (kRegularCount 4)) 17 ∧
     IsLeastCenterCutoff (WeakLogConcaveAt (kRegularCount 5)) 42) ∧
    (IsLeastCenterCutoff (CubicTuranAt (kRegularCount 3)) 185 ∧
     IsLeastCenterCutoff (CubicTuranAt (kRegularCount 4)) 64 ∧
     IsLeastCenterCutoff (CubicTuranAt (kRegularCount 5)) 137) :=
  ⟨recovered_dongJi_logConcavity_minima, recovered_dongJi_cubic_minima⟩

-- Every theorem, including admission-free support and admitted-dependency
-- support, has an explicit transitive audit.
#print axioms kRegularPartitionsFintype
#print axioms kRegularCount
#print axioms p
#print axioms jensen
#print axioms ordinaryCutoff
#print axioms regularCutoff
#print axioms cutoffRatio
#print axioms kRegularCount_eq_restricted_card
#print axioms kRegularCount_zero
#print axioms kRegularPartitions_nonempty
#print axioms kRegularCount_pos
#print axioms kRegularCount_eq_p_of_lt
#print axioms jensen_coeff
#print axioms kregular_jensen_coeff_top_pos
#print axioms jensenTail_mono
#print axioms weakLogConcaveAt_shift
#print axioms cubicTuranAt_shift
#print axioms chen_cubic_historical
#print axioms chenJiaWang_jensen_historical
#print axioms sloane_distinct_eventual_historical
#print axioms kregular_jensen_eventual
#print axioms kregular_jensen_minimal_table
#print axioms ordinary_jensen_eventual
#print axioms ordinaryCutoff_isLeast
#print axioms regularCutoff_isLeast
#print axioms cutoff_stability_conjecture
#print axioms cutoff_ratio_eventually_bounded_conjecture
#print axioms cutoff_ratio_possible_convergence_candidate
#print axioms recovered_dongJi_cp1
#print axioms recovered_dongJi_logConcavity_minima
#print axioms recovered_dongJi_cubic_minima
#print axioms recovered_dongJi_order_d
#print axioms recovered_dongJi_all_minima

end Sorry.Enumerative.CraigPunClaims
