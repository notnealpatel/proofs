# Booker, *On Mullin's second sequence of primes*: complete source audit

## Selection, provenance and limits

This Round-3 lane selected **only arXiv:1107.3318v2**, following the accepted
`Round2Outcome.md` / `manifest.json` reference frontier: graph reference
OpenAlex **W2050171281**, DOI **10.1515/integers-2012-0034**. The primary text
itself, not metadata, supplies all mathematical claims below. It was retrieved
with `tool_arxiv("1107.3318v2")` and its **complete available 616-line,
26,922-byte TeX** was read, including footnote, proofs, side clauses and the full
bibliography. Local retrieval:

`/tmp/yah/dl/01a17150-ed55-71aa-ab8a-e84987b5d2e7/arXiv-1107-3318-v2/paper.tex`

SHA256: `24e3fe38b64f08461f6925717f6e6a8d00d2603bcf335404e9624062369a24a1`.

The source has an empty `\date{}`; the pinned version, rather than an invented
source date, identifies this inspection. No inaccessible external figure/text
was encountered in this TeX. No v1/journal comparison, cited-primary inspection,
or current-literature status survey is claimed. In particular, references to
Mullin, Cox–van der Poorten, Shanks, Naur, Odoni and Selfridge are statements
**reported by this selected paper**, not independent reads of those works.
Canonical OEIS evidence is a separate seed audit, not a second selected paper.

## Complete open/historical inventory

IDs are local to this pinned version, qualified `booker2011:*` in the JSON.
The manifest schema has no `resolved`/`historical` status: such rows use `blocked`
with explicit **RESOLVED / NOT OPEN / proof not translated** notes. `blocked` in
these rows does NOT mean the mathematical question was still open in this paper.
Every precise new conjectural assertion has a full-domain Lean admission. A
polarity-free question is not turned into an arbitrary asserted answer.

| ID | TeX location | Claim and disposition |
|---|---|---|
| M01 | 60–71; §2 item1,132–144 | Does the least-factor sequence contain every prime? Shanks conjectures yes. **Duplicate** accepted `booker2016:C1`, `EuclidMullinClaims.euclidMullin_covers_every_prime`; source index1 = Lean0. |
| M02 | 60–63,71–95 | Does the largest-factor sequence contain every prime? **Historical question resolved negatively** by this paper's Theorem1, more strongly infinitely many omissions. Not a new open conjecture or Lean admission. |
| M03 | 60–63,68–71 | If the first sequence does not cover primes, is its membership set recursive? **Polarity-free question**. Genuine proposition `firstMembershipIsRecursive` defined using mathlib `ComputablePred`, no answer asserted. Coverage C1 would make this prime-range predicate decidable; this is not a proof of C1. |
| M04 | 60–63,92–95 | Is membership in the second sequence recursive? **Explicitly still open in source**, no polarity chosen. Genuine proposition `secondMembershipIsRecursive`; distinct from implementing the term recurrence, which is computable. |
| M05 | footnote63–67; table48–56 | Is the second sequence monotonic (and hence recursive)? **Historical, answered negatively by Naur**. Table gives P9=4680225641471129 > P10=1368845206580129. One descent does not prove M06. |
| M06 | footnote66–67 | Are there infinitely many n with Pn>P(n+1)? **New precise open assertion**, `infinitely_many_descents`; infinite set of actual indices, not repeated witnesses. |
| M07 | 71–76 | Cox–van der Poorten omit all primes<53 except2,3,7,43; this paper says the method plus Wagstaff computation extends through primes<79 with same exceptions. **Reported resolved finite exclusions**, not separately proved or computationally certified here. |
| M08 | 77–91 | Cox–van der Poorten's conjecture: infinitely many primes omitted. **Resolved by Theorem1 of this paper**, also already recorded in accepted source audits. No new open admission. |
| M09 | 77–80; algorithm193–226 | CV's method always decides whether a prime occurs. **New precise conjecture** encoded by eventual finite parity-system exclusion for every omitted prime: `cv_method_eventually_excludes_every_omitted_prime`. Occurrences have ordinary finite positive witnesses. Exact certificate, domains and unpaid bridges below. |
| M10 | 79–80 | At least one of the two CV conjectures (M08,M09) is true. **Reported proved relation**, and M08 now true by Theorem1. Not an independent open assertion. |
| M11 | Theorem1,83–91; proof320–354 | Ordered omitted primes Qn satisfy limsup log Q(n+1)/log(Q1…Qn) ≤1/(4√e−1). Proof also gives Q(r+1) ≪ε (Q1…Qr)^(1/(4√e−1)+ε), including r=0 start with empty product1. **Theorem, not open**; proof not translated. Constant and ordering retained, not replaced by mere infinitude. |
| M12 | 103–110 | Under GRH for quadratic Dirichlet L-functions, Q(n+1)=O(log²(Q1…Qn)); hence #{n:Qn≤x} ≫√x/log x for sufficiently large x. **Conditional source assertions, not unconditional conjectures**. Product/omitted-prime ordering as M11; asymptotic constants do not vary with n/x. GRH itself is an invoked background hypothesis, not a newly mined standalone universal assertion. |
| M13 | 110–113 | Likely the set of occurring Pn has density0 **in the primes**. **New precise conjecture**, `largest_range_has_prime_density_zero`, distinct relative count / all-prime count tends to0, not density among all integers and not logarithmic density. |
| M14 | Theorem2,116–125; proof484–548 | If second membership is nonrecursive, occurring primes have logarithmic prime density0 (explicit reciprocal-prime sum quotient). End of proof also bounds the upper natural prime density by ∏i(1−1/Pi), and hence ≤0.277056 using table1; existence of natural density is not claimed. **Conditional theorem and side clauses, not an unconditional proof of M13**; proof not translated. |
| M15 | §2 item1,133–144 | Shanks' random-invertible-residue reasoning until a fixed prime occurs motivates M01. **Duplicate/motivating heuristic**, not a separately quantified stochastic/equidistribution theorem. The source warns that a finite-field polynomial analogue is false in general. No transfer to all seeds or graph paths. |
| M16 | §2 item2,154–159 | Every Sylvester number sn is squarefree, empirical evidence. **New precise conjecture**, `all_sylvester_numbers_squarefree`; s0=2 included. |
| M17 | §2 item2,145–163 | If all Sylvester terms are squarefree, the accumulated all-prime-factor set Sn has product ∏(i<n)si, with S0 empty; hence its primes divide some Sylvester number. **Conditional source identity**, not an unqualified equivalence or proved Lean bridge. Source displays inconsistent introductory indexing `{sn}_{n=1}∞` but explicitly defines s0=2; we follow the explicit recurrence. |
| M18 | §2 item2,164–170 | Odoni reportedly proves Sylvester prime-divisor set density0; the greedy all-factor variant thus “likely yields a very thin subset of the primes.” **Reported theorem plus qualitative expectation**, no new precise density formula/polarity manufactured for the greedy set without paying M17 bridge. Retained as blocked qualitative research item. |
| M19 | §2 item3,171–179 | Pomerance's unused-prime divisor-of-d+1 greedy variant covers every prime, and rn is nth prime for n≥5. **Reported resolved**, not the Chua recurrence and not a new open claim. Proper divisors are allowed and freshness is required; no parallel object formalized. |
| M20 | §2 item4,180–188 | Selfridge minus-one largest-factor sequence starts3; some omissions already proved. Theorem1 (including infinitude and the displayed omitted-prime bound) remains true after small proof modifications. **Source theorem extension, not an open conjecture**; not confused with plus-one orbit, not translated here. |

**Totals:20 inventory rows:4 `formalized_sorry`,2 `duplicate`,14 `blocked`**
(the latter explicitly distinguish historical/resolved, conditional source results,
polarity-free questions and qualitative prose). This is not a count of20 open
problems. All precise **new conjectural assertions** in this one paper are the
four admissions. No source conjecture has been proved by this batch.

Coverage of remaining prose: §1's Burgess nonresidue exponent is background
explaining Theorem1's constant, not an additional open conjecture to formalize.
Theorem2's generalized modulo-Pi exclusion strategy (§3,356–386) is described as
unlikely to improve practical CV exclusion, with potentially useful higher-prime
constraints if the original method fails; this is not a quantified performance
claim. Lemmas1–4 and their proofs are source theorem machinery, not mined open
problems. References' article titles (e.g. Artin's conjecture) do not create
additional assertions. The entire bibliography was read without selecting it.

## Reuse, full type map and mathematical fidelity

`MullinSecondClaims.lean` imports accepted `GraphClaims.lean` and
`Mathlib.Computability.RE`; `autoImplicit=false` is explicit. It uses
`largestTerm n := largestPrimeFactor (rightmostNode n + 1)` with the **accepted**
actual rightmost-node recurrence. Zero is the empty prefix product1 and labels
start2. `prefix_product` proves the exact product of preceding labels;
`largestTerm_prime`, `largestTerm_dvd`, `largestTerm_zero` prove safe prime use,
actual divisibility and initial condition. The maximum is the accepted finite
prime-factor supremum, not an arbitrary divisor. The accepted positivity lemma
ensures its argument>1, avoiding totalized zero/one behavior.

- **M06**: `Set.Infinite {n : ℕ | largestTerm (n+1) < largestTerm n}`. Source
  Pn>P(n+1), n≥1, is exactly translated by source n=Lean n+1.
- **M09**: `∀ q : ℕ, Nat.Prime q → ¬ largestOccurs q → ∃ N : ℕ,
  cvExclusionCertificate N q`. All omitted primes, no size cutoff. A certificate
  has N≥1, q absent from firstN terms, and inconsistent finite character rows.
- **M13**: `Tendsto (fun B : ℕ => (occurringPrimeCount B : ℝ) /
  (primeCount B : ℝ)) atTop (𝓝 0)`. Both finite counts include cutoff B; numerator
  counts **distinct primes in the actual infinite orbit range**, not visits.
  Integer cutoffs express prime-set natural density; extending to real cutoffs
  via floors is an elementary but unpaid kernel bridge. Small B with denominator0
  use totalized real division and do not affect the atTop limit.
- **M16**: `∀ n : ℕ, Squarefree (sylvester n)` with genuine recurrence
  s0=2, s(n+1)=1+s(n)(s(n)−1). `sylvester_two_le` proves truncated subtraction is
  exact. `sylvester_eq_one_add_prod` proves equality with source's displayed
  prefix-product recurrence, including n=0 empty product.

No C2 seed convention was changed. This source defines the two specific
empty-prefix deterministic orbits, not a covering path from arbitrary seed.
It does not settle accepted C2's existential-seed ambiguity. Graph coverage by
union of paths, largest-branch node equidistribution (G07), density of prime
labels, and existence of one covering path are all distinct.

### CV certificate: source justification and unpaid kernel bridges

Primary TeX193–226 explicitly supplies the system:

1. Factor 1+P1…Pn as increasing primes qj with largest qr=P(n+1).
2. The product of Kronecker(-4,qj)^kj equals−1, because that number is3mod4.
3. For each fundamental discriminant d dividing the prefix, the d-row product
   equals1. CV specifically used **|d| equal to a known Pi** (210–212).
4. This is solved over F₂; the source calls the equivalent formulation a
   discriminant composed of known Pi matching the−4 row on initial missing primes
   (220–226). Such product rows are already in the span; they are not silently
   additional independent constraints.

Our columns are exactly primes≤q absent from computed prefixN. At a hypothetical
later occurrence of q, all factor primes are≤q because q is the **largest** factor;
known primes cannot divide one plus a prefix containing them. Exponent parities
are Boolean variables on `Fin(q+1)`; irrelevant noncandidate coordinates do not
matter. The−4 row must have product−1; odd known-prime rows have product1.
For odd prime p the unique fundamental discriminant of absolute value p is p if
p≡1mod4, else−p; this is `signedPrimeDiscriminant`. There is none of absolute
value2, so that row is skipped. `two_mem_knownPrimes` and
`cvCandidate_prime_ne_two` are **proved** and ensure prime denominators are not2
when N≥1. The source uses Kronecker; Lean uses `jacobiSym` **only on odd prime
candidate denominators**, where it agrees, not an asserted extension at2.
The integer row signs are actual character values, not opaque certificate atoms.

**Unpaid Lean obligations (not support theorems):** equivalence of these sign
products with the source's F₂ linear algebra, discriminant facts/character
identities, exhaustibility/computability of the bounded assignment test and
orbit generation, soundness of exclusion for the future largest-factor orbit,
and the implication of the admitted termination conjecture to
`secondMembershipIsRecursive`. No theorem claims these bridges proved. In
particular `cvExclusionCertificate` is not defined as nonmembership, and the
conjecture is not tautologically true by its definition. The later generalized
modulo-Pi strategy of Theorem2 is **not** substituted for CV's original system.

## Checked Lean evidence and diagnostics

Final commands (success-dependent bounded task,600-second limit):

```sh
mkdir -p /tmp/mullinsecond-lib/Sorry/Mining/NumberTheory
lake env lean -DautoImplicit=false -o /tmp/mullinsecond-lib/Sorry/Mining/NumberTheory/EuclidMullin.olean Proofs/Sorry/Mining/NumberTheory/EuclidMullin.lean
lake env bash -c 'LEAN_PATH=/tmp/mullinsecond-lib:$LEAN_PATH lean -DautoImplicit=false -o /tmp/mullinsecond-lib/Sorry/Mining/NumberTheory/GraphClaims.olean Proofs/Sorry/Mining/NumberTheory/GraphClaims.lean'
lake env bash -c 'LEAN_PATH=/tmp/mullinsecond-lib:$LEAN_PATH lean -DautoImplicit=false -o /tmp/mullinsecond-lib/Sorry/Mining/NumberTheory/MullinSecondClaims.olean Proofs/Sorry/Mining/NumberTheory/MullinSecondClaims.lean' > Proofs/Sorry/Mining/NumberTheory/MullinSecondCompile.log 2>&1
lake env bash -c 'LEAN_PATH=/tmp/mullinsecond-lib:$LEAN_PATH lean -DautoImplicit=false Proofs/Sorry/Mining/NumberTheory/MullinSecondProbe.lean' > Proofs/Sorry/Mining/NumberTheory/MullinSecondProbe.log 2>&1
```

Final new module and probe **exit0**, Lean4.33.0-rc1. The final compile has exactly
4 intentional sorry warnings and12 printed axiom records: **8 support proofs
transitively exclude `sorryAx`;4 source admissions include `sorryAx`**. The
supports use at most propext/Classical.choice/Quot.sound. No native_decide,
new axiom, enlarged trust mechanism or admitted definition. Imported GraphClaims
contains admissions, but these8 proofs do not depend on them (actual transitive
axiom reports checked). All generated `.olean` files are in `/tmp`, not the repo.
The probe independently prints actual definitions and elaborated signatures.

Historical development: the first new-module compile failed in the Sylvester
product bridge at a rewrite; it was fixed using the induction equality and exact
Nat subtraction, then the entire module/probe reran successfully. The failed
build's automatic sorryAx on that unfinished support is not final proof evidence.
A focused API source lookup also included nonexistent
`Mathlib/Computability/Computable.lean`, returned exit2, and was replaced by actual
`RE.lean`/`Partrec.lean` inspection. These failures did not establish API absence.

`leandoc` was actually available. Exact `jacobiSym`, `ComputablePred`, `Nat.Primes`
queries succeeded; concept searches for computability and Sylvester were inspected.
The latter primarily found polynomial Sylvester matrices, not this recurrence;
no absence inference was made. An oversized concept result spilled to
`/tmp/yah/spill/01a17150-ed55-71aa-ab8a-e84987b5d2e7/bash-KUlXkkH.txt` and was
parsed locally, not rerun. Compiler probes verified decisive names and binders.

## Exact experiment evidence and limits

Actual Sage interpreter `/opt/sage-10.9/bin/python`, Sage10.9; import succeeds.
`SAGEDOC_PYTHON` was explicitly set to that path; `sagedoc kronecker_symbol`
returned an exact public-export hit. Documentation is not execution evidence.

```sh
/opt/sage-10.9/bin/python Proofs/Sorry/Mining/NumberTheory/MullinSecondExperiments.py > Proofs/Sorry/Mining/NumberTheory/MullinSecondExperiments.log 2>&1
```

Final **exit0**. `proof.all(True)`, proof-enabled exact factorization and
`ZZ.is_prime(proof=True)` checks; product reconstruction verifies each factorization.
First6 largest labels `[2,3,7,43,139,50207]` agree with primary table/canonical OEIS.
For targets5,11,13,17,19 at prefix6, **all** candidate parity assignments (at most
2⁵) were enumerated; none satisfies the rows. Actual candidate/row data is retained
in the log. These are exact finite system checks, not kernel proofs of exclusion
soundness or universal termination. Sylvester indices0..6 factor squarefreely;
values/factorizations retained. Arithmetic runtime0.0016155000193975866s.

Initial experiment failed because the public `is_prime` export did not accept
`proof=True`; corrected to integer-method `p.is_prime(proof=True)` and reran.
No failed run is counted as a finite check. No density/infinite-descent inference
is drawn from bounded computations. The finite common prefix of Sylvester and
largest-factor labels ends before index4: Sylvester gives1807=13·139, largest
branch chooses139. This guards against conflating the two objects.

## Durable frontier

- **EXPLORED:** arXiv1107.3318v2 is fully inventoried, not an unread lead. Reuse
  accepted largest-factor node objects plus these label/product bridges. Do not
  claim A000946 mathematically absent merely because its ID was absent.
- **ACTIONABLE:** prove the unpaid CV certificate soundness/finite-computability
  bridges against the actual imported orbit; then relate termination to the
  ComputablePred question. Never use the admitted termination theorem to prove
  certificate soundness.
- **OPEN AS SOURCE VERSION:** M06,M09,M13,M16 are admitted, not proved. Current
  literature status was not surveyed; historical resolved assertions remain
  explicitly separate. M03/M04 retain question polarity, not invented answers.
- **UNRESOLVED:** accepted C2 seed ambiguity is preserved. This paper is not
  primary evidence settling Mullin's original seed convention.
- **RETAINED CONDITIONAL BRIDGE:** M17's all-factor/Sylvester identity needs its
  own actual set recurrence and proof if pursued; no new paper selected now.
