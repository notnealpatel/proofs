# Wooley v1 — complete source and fidelity audit (Round 4 lane 1)

## Selection, pinning, and full-read evidence

The accepted frontier `arXiv:1607.05267` was selected, not a fresh topic:
`Research.md`39 records Wooley as citing neighbor **OpenAlex W2496477008** of
Booker W2412425634. Accepted `manifest.json` retains the unread action;
`Round3Outcome.md` recommends exactly one evidenced unread source if a paper is
selected. This round selects **no second primary** and no new OEIS entry.

Direct retrieval: `tool_arxiv("1607.05267")`, canonical landing
`https://arxiv.org/abs/1607.05267`, then explicit
`tool_arxiv("1607.05267v1")`. Landing HTTP200, 39,798 bytes, confirms v1,
submitted 17 July 2016; no v2 is listed. Stable identity:
Trevor D. Wooley, *A superpowered Euclidean prime generator*,
**arXiv:1607.05267v1**, journal DOI **10.4169/amer.math.monthly.124.4.351**.
The journal version is NOT selected or compared. Landing metadata has k>1 in
its abstract whereas the primary TeX has k≥1; theorem domains follow the TeX,
not landing metadata. No assertion about later literature status is made.

Complete available pinned TeX: **280 lines, 11,893 bytes** (including CRLF bytes),
SHA256 **9161728d1e027bd5af518f8ab4ba37e12b86db3fa71085508baa6083613b84b3**.
Retained byte-for-byte as `WooleyPrimary.tex`. The unversioned and pinned downloads
compare equal. The entire available file was read: macros/front matter 1–179,
all substantive prose 182–256, proof 226–234, bibliography 260–278,
end-document280. No unread appendix, footnote, or ancillary file was returned.
Line anchors below refer to that retained file, not journal pagination.
This establishes complete *available source* inspection, not comparison to PDF
or other editions. Source bibliography262–264 explicitly cites accepted
**arXiv:1605.08929v1**; prose200–202 uses its complementary-divisor prime object.
Thus the retained citation/shared-object frontier connection is primary-verified.

## Complete conjecture/question/historical/result inventory

There is **one explicit open conjecture**, W02, and it is an exact duplicate of
accepted C1. There are **zero new open conjectures** and zero new polarity-free
questions. Six new precise **resolved source-result translations** are admitted
in Lean. Admitting their proofs is NOT reclassifying them as open. Schema kind
`problem` is used only because the ledger permits conjecture/question/problem,
not theorem; each such row explicitly says resolved source result. Historical
material is retained rather than discarded. Repeated abstract claims do not
inflate the count.

| ID | Primary TeX location | Complete assertion and disposition |
|---|---|---|
| `wooley2016:W01` | 182–187 | Euclid: for a finite prime set S, all prime divisors of ∏S+1 lie outside S; the least divisor>1 is prime and new, yielding infinitude of primes. Historical resolved, not a new conjecture. Standard duplicate family: Mathlib `Nat.exists_infinite_primes`; accepted ordinary orbit's primality/divisor/minimum supports cover its specific recurrence. No claim that those sequence supports alone prove the arbitrary-finset statement. No new admission for elementary historical context. |
| `wooley2016:W02` | 187–193 | Start p₁=2, p_(k+1)=least divisor>1 of p₁⋯p_k+1 for k≥1. Does this *fixed deterministic orbit* contain every prime? Widely conjectured yes, source reports open since Mullin1963. Exact duplicate `booker2016:C1`, also `booker2011:M01`; reuse `EuclidMullinClaims.euclidMullin_covers_every_prime`. Source index1=Lean0. No new admission and no current-literature claim. |
| `wooley2016:W03` | 194–198 | Pomerance: choose the least unused prime dividing some d+1, d∣n=∏prefix; start2. It covers every prime. Reported resolved, duplicate of accepted `booker2011:M19` and `BookerSourceAudit.md` historical Pomerance inventory. Freshness and all divisors, not proper-divisors-only, are retained. Not Chua or ordinary Euclid. |
| `wooley2016:W04` | 198–199 | Same Pomerance sequence has p_k equal to the kth smallest prime for every k≥5; source attributes verification to extensive computation. Resolved reported side clause of the same accepted M19, not a new conjecture, no fresh certificate claimed here. Source k≥5 corresponds to zero-index≥4. |
| `wooley2016:W05` | 200–208 | Booker: selecting divisors d∣n and primes p∣d+n/d allows choices at successive stages so the resulting generalized Euclid sequence delivers every prime. Reported resolved, duplicate of the main accepted Booker source result inventoried in `BookerSourceAudit.md` (especially the main-theorem discussion). This is existence of a covering choice path, NOT coverage by every path, and NOT deterministic Chua conjecture C3. The follow-up ambiguity prose describes witness/divisor choices, not an additional numerical conjecture. |
| `wooley2016:W06` | abstract176–178; Theorem1 210–213;217 | Start p₁=2; with n=∏_(i≤k)p_i, set p_(k+1)=least divisor>1 of n^(n^n)−1, k≥1. Then p_k is kth smallest prime for every k≥1. Main resolved theorem, new precise translation `superpowered_generator_in_prime_order`. The abstract/product-of-first-k formulation is the same assertion, not another conjecture. |
| `wooley2016:W07` | Lemma2 222–234 | For every integer n>1 (hence positive natural), the least prime divisor of n^(n^n)−1 is the smallest prime not dividing n. New resolved lemma translation `tower_leastFactor_is_smallest_absent`. No squarefree or primorial hypothesis is added. Proof-side inequalities and exponent divisibility are inventoried below. |
| `wooley2016:W08` | 236–239 | Theorem1 remains valid replacing n^(n^n)−1 by n^(n^m)−1, m=ceil(log n/log2). Same explicit seed2, actual prefix recursion and full prime order, not just coverage. New resolved prose-result translation `reduced_generator_in_prime_order`. Literal real logarithm/ceiling in the definition; no unpaid Nat.clog equivalence is assumed. |
| `wooley2016:W09` | 240–242 | If n is product of first k primes (k≥1) and q is the (k+1)st, ALL primes p with q≤p<2q divide n^(n^n)−1. Lower bound nonstrict, upper strict; no claim that these are all prime factors. New resolved prose-result translation `interval_primes_dvd_tower`. |
| `wooley2016:W10` | Theorem3 249–253 | For integer N>1, smallest prime strictly exceeding N is least divisor>1 of (N!)^((N!)^(N!))−1. New resolved theorem translation `factorial_tower_next_prime`; conjunction explicitly includes the least-divisor property among all integer divisors. |
| `wooley2016:W11` | 253–256 | Affirmative reader exercise/refinement credited to Andrew Booker and Andrew Granville: for EACH natural N, smallest prime exceeding N is least divisor>1 of (N!)^(N!)−1. This is a precise asserted refinement, not a polarity-free new open problem. New resolved exercise translation `factorial_refinement_next_prime`, all Lean naturals including0. Boundary consistency is proved separately; no silent N>1 restriction. |

### Proof clauses and nonclaims (full-reading checks)

W07 proof fixes π=smallest prime not dividing n and distinct prime factors
p₁,…,p_k of n. It asserts:
π≤p₁⋯p_k+1≤n+1; every prime divisor of π−1 is among the p_i;
p_i^n≥2^n≥n+1≥π; π−1∣(p₁⋯p_k)^n and hence π−1∣n^n.
Writing n^n=λ(π−1), Fermat and π∤n yield
n^(n^n)=(n^λ)^(π−1)≡1 modπ and π∣n^(n^n)−1.
These are *proof intermediates of W07*, not independent open problems or extra
source-level result rows. Their kernel proofs remain unpaid inside the admitted
W07 proof, not claimed completed by numerical checks. W09 relies on extension of
this argument; it is explicitly inventoried despite being only prose.

The computational-value sentence215–216 (“less than nanoscopic”), the
zero-knowledge rhetorical demand244–247, and similarity to Pollard p−1 218–220
are explanatory/value judgements, not precise open assertions. Bibliography has
exactly four entries: Booker1605.08929v1; Crandall–Pomerance2005; Mullin1963;
Pollard1974. None is selected as a second new primary. No OEIS comment is used.

## Semantic and identifier deduplication; actual object reuse

`WooleyDedup.py` scans all `.lean/.md/.json/.tex` files in the entire `Proofs/`
and `Palomar/` trees, excluding this lane's `Wooley*`/`Round4Source*` files:
**2002 files / 32,752,696 bytes** at this assigned accepted-base workspace.
These are explicit extension-filtered filesystem counts, NOT a claim to count
all tracked files or all metadata/binary/log formats. Exact screen expressions,
hits, and decisive accepted-file SHA256 values are in `WooleyDedup.log`.

Identifier hits concern retained frontier/discovery records, not formalized
Wooley results. Mathematical screens additionally check same-base nested powers,
factorial/minFac combinations, factorial-power-minus-one candidates, ordered-prime
and Euclid generators, and reusable primorial definitions. An initial overly
broad tower screen produced802 lines/214 files; this was narrowed to same-base
towers to avoid equating ordinary products of powers with exponent towers.
Search outputs are candidate discovery, not a complete theorem-equivalence solver.

Decisive inspected objects/types:
- `EuclidMullin.lean`: actual least-factor prefix orbit; W02 exact duplicate C1.
  Chua's complementary-sum product is different from both Wooley towers.
- `BookerSourceAudit.md` main theorem and Pomerance history;
  `MullinSecondSourceAudit.md` M19: W03/W04/W05 already inventoried. W05 must
  not be misidentified with C3 (deterministic least choice).
- `A137328Refutation.lean`20–43: accepted `primorialFirst k` literally is
  ∏_(i<k)Nat.nth Nat.Prime i. It is **imported and reused** for W09. Compiler
  `#print` confirms the definition; no parallel lookalike or bridge by naming.
- `A272766Refutation.lean` concerns multiplicative-order/primorial exponents,
  not a tower generator; `A263100Refutation.lean` uses minFac to divide
  factorials, not factorial self-power minima. FactorialSeparation and E1058
  near hits likewise concern factorial divisibility, not these selectors.
- Same-base constant towers in `A213859EntryListsFour.lean` concern fixed
  points of an arithmetic function, not least primes absent from n.

No equivalent W06–W11 assertion was found among the screened and inspected
candidates. That is scoped corpus nonduplication, not literature novelty or
proof that no alpha-renamed/equivalent encoding exists. No new OEIS seed is
claimed. The ordinary Euclid orbit is NOT redefined; only the genuinely new
Wooley transformation and its reduced-exponent variant receive new recursions.

## Source-to-type and nonvacuity map

`WooleyClaims.lean` imports accepted EuclidMullin and A137328Refutation.
`generatedProduct F 0=2`; successor multiplies by minFac(F(prefix));
`generatedPrime F 0=2`; next label uses that actual prefix. F is instantiated
by the literal tower functions in the two source-order assertions, not chosen
to satisfy their conclusions. Proved `generatedProduct_eq_prod` exposes the
product of exactly k+1 actual labels. Source p₁=Lean0; no empty-prefix tower
shortcut is used to conceal the initial condition.

All exponents associate right. `reducedTowerMinusOne` uses
`⌈Real.log (n:ℝ)/Real.log 2⌉₊` literally; positivity of generated prefixes is
proved for every F. The source-result claims remain admitted, so universal
prime-order or reduced-tower nontriviality is not falsely claimed proved.
`Nat.nth Nat.Prime k` is zero-indexed and its actual Mathlib definition/signature
are checked. Full prime order implies coverage but is not weakened to coverage.

`smallestPrimeNotDividing` includes primality, nondivisibility AND comparison
with every absent prime. `smallestPrimeAbove` includes primality, N<p AND all
competing primes strictly above N. `leastDivisorOverOne` quantifies ALL d>1,
not only prime competitors. `minFac_is_leastDivisor` proves the exact bridge
for every a≠1; `towerMinusOne_gt_one` proves that n>1 does not reach a=0/1.
Natural subtraction is therefore exact on W07's domain. Every source type has
satisfiable assumptions (finite checks include n2,6 and k1..4).

At N=0/1, N!=1 so the final-refinement value is0, NOT1. Divisibility is the
literal integer relation, so every positive integer divides0 and its least
divisor>1 is2. `minFac_boundaries` proves minFac0=2 and minFac1=1;
`factorialRefinement_boundaries` proves the actual zero values and correct
smallest-prime/least-divisor conditions. The probe separately rejects
`leastDivisorOverOne 1 (minFac 1)`. No use of `Nat.divisors 0` (which is empty)
or false “positive prime factor of zero” convention enters the source claim.
Lean's inclusion of0 in naturals is stated explicitly; even if a reader uses
positive naturals, the documented boundary extension is independently valid.

## API discovery and actual Lean checks

`leandoc` is available at `/home/exedev/go/bin/leandoc`. An initial conventional
`leandoc --help` diagnostic returned JSON mode miss (the interface interprets it
as an identifier); this is NOT evidence documentation is unavailable. Concept
queries `Nat.nth Nat.Prime` and `natural ceiling logarithm` returned large search
objects (20,036 and3,219 matches). Overflow output was consumed from its spill,
not rerun as another discovery request. Exact followups inspected signatures,
bodies/docstrings for Nat.minFac, Nat.nth, Nat.ceil, Real.log,
Nat.le_self_pow, Nat.one_lt_pow, Nat.minFac_pos, Nat.minFac_prime,
Nat.minFac_le_of_dvd and Nat.nth_prime_zero_eq_two. Actual `#check/#print` in
`WooleyProbe.lean` verify decisive APIs and binders in this environment, including
accepted primorial definition. Selected diagnostics are retained separately.

Lean version **4.33.0-rc1**, commit
`62eed1db4d67327ec8120be05f1a1b0847d74561`, Release. Actual dependency compilation:

```sh
mkdir -p /tmp/wooley-round4-lib/Sorry/Mining/NumberTheory /tmp/wooley-round4-lib/NumberComplexity
lake env bash -c 'export LEAN_PATH=/tmp/wooley-round4-lib:$LEAN_PATH
lean -DautoImplicit=false -o /tmp/wooley-round4-lib/Sorry/Mining/NumberTheory/EuclidMullin.olean Proofs/Sorry/Mining/NumberTheory/EuclidMullin.lean &&
lean -DautoImplicit=false -o /tmp/wooley-round4-lib/NumberComplexity/A137328Refutation.olean Proofs/NumberComplexity/A137328Refutation.lean'
```

Both dependencies compiled successfully; initial combined run then failed only
at the new module's `decide` for minFac1 (irreducible reduction), retained in
`WooleyInitialCompile.log`. Replaced by `simp`, not an admission. Module final:

```sh
lake env bash -c 'export LEAN_PATH=/tmp/wooley-round4-lib:$LEAN_PATH
lean -DautoImplicit=false -o /tmp/wooley-round4-lib/Sorry/Mining/NumberTheory/WooleyClaims.olean Proofs/Sorry/Mining/NumberTheory/WooleyClaims.lean > Proofs/Sorry/Mining/NumberTheory/WooleyCompile.log 2>&1 &&
lean -DautoImplicit=false Proofs/Sorry/Mining/NumberTheory/WooleyProbe.lean > Proofs/Sorry/Mining/NumberTheory/WooleyProbe.log 2>&1'
```

Module final exit0, six intentional sorry warnings, zero errors. Probe initial
failure (`norm_num` after unnecessarily unfolding minFac stuck at minFacAux15)
is retained `WooleyInitialProbe.log`; removing that over-unfolding gives final
probe exit0, zero warnings/errors. Final module and imported probe each print
**all14 named theorem axiom sets**: eight supports exclude `sorryAx`; all six
source-result translations include it. Full output retained in both final logs,
not abbreviated to counts. At most `propext`, `Classical.choice`, `Quot.sound`
for supports; no native_decide, new axiom, unsafe proof, or enlarged trust
mechanism. Importing admitted C1 does not make supports depend on it: transitive
axiom output verifies this. Parent handles the separate normal Lake target build;
this lane does not claim that check or the final integrated batch.

## Exact finite experiments (not proofs)

Actual Sage interpreter `/opt/sage-10.9/bin/python`, **Sage10.9**;
minimal `sage.all` import and `ZZ(7).is_prime(proof=True)` succeeded.
`sagedoc` is available, exact public `prime_range` query succeeded with
`SAGEDOC_PYTHON=/opt/sage-10.9/bin/python`; docs do not stand in for execution.

```sh
/opt/sage-10.9/bin/python Proofs/Sorry/Mining/NumberTheory/WooleyExperiments.py > Proofs/Sorry/Mining/NumberTheory/WooleyExperiments.log 2>&1
```

Exit0, proof.all(True), runtime **22.776431163947564 seconds**. Bounds/results:
- All integers n=2..200: actual least tower prime divisor equals least absent
  prime; every smaller prime checked, and (π−1)∣n^n checked with multiplicities.
  Reduced exponent also checked on this finite domain (stronger than just source
  primorials, but not elevated to a new universal assertion).
- Actual tower and reduced-generator initial prime list **[2,3,5,7,11]**;
  prefix products2,6,30,210. All interval residues for q≤p<2q are0: q3 gives3,5;
  q5 gives5,7; q7 gives7,11,13; q11 gives11,13,17,19.
- Factorial double-power minima for N=0..30; triple for N=0..10 (0/1 are documented
  extra checks beyond source Theorem3). Correct q2 at0/1, q3 at2, q5 at3/4, etc.

Python exact modular powers use the literal full inner exponent n**n/f**f,
not a heuristic/Fermat-period substitution or floating approximation. No giant
outer power is materialized, and no full factorization is claimed. Enumerated
prime lists have Sage certified integer primality AND independent exhaustive
trial-division completeness on these small bounds; checking a witnessed divisor
without excluding smaller primes is not used. Integer bit length implements
ceil(log₂n) for experiments with exact bounding inequalities; Lean deliberately
keeps real logarithms, so no hidden computational bridge is claimed. Finite
agreement neither proves any universal source theorem nor refutes an open claim.

## Durable outcome/frontier

- Selected source is **EXPLORED**, fully read; do not select again as unread.
- **0 new open conjectures, 6 new admitted resolved-result translations,
  8 proved support theorems**,11 inventory rows (6 formalized_sorry,5 duplicate).
- First proof target if continuing this source: prove W07 by factorization
  exponent divisibility and Fermat; derive W06 and W10 only after it is kernel
  proved. W08 needs literal-ceiling bounds or a proved Nat.clog bridge. W09 needs
  the full interval argument, not merely next-prime divisibility. W11 is a
  distinct smaller-exponent theorem, not immediate by replacing the exponent.
- C1 remains the already accepted open assertion; this paper supplies no proof.
  C2 finite-seed ambiguity is untouched. Pomerance's least-unused-prime rule is
  not confused with Chua or existential complementary-sum choices.
- No manifest or accepted file is edited by this lane. Additions JSON is a
  parent-owned merge handoff with exact existing schema, not an integrated-ledger
  validation claim. Source fidelity, elaboration, axioms, experiments and schema
  checks remain distinct evidence layers.
