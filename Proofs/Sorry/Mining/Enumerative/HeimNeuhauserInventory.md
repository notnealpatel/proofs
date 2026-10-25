# Heim–Neuhauser: complete primary inventory and source-to-definition audit

## 1. Selected primary, exact version, and completed reading

Bernhard Heim and Markus Neuhauser, **Inequalities for k-regular partitions**,
*Research in Number Theory* **12**, article **3** (2026), DOI
<https://doi.org/10.1007/s40993-025-00684-0>. Publisher version: received
16 June 2024, accepted 5 November 2025, **published online 18 December 2025**.
The 2026 volume and 2025 online date are not competing source versions.
Indexed incoming lead supplied by the parent: **W7115929451**; that identifier
is metadata, not the evidence for any mathematical assertion below.

**All ten pages of the full publisher PDF were read**, including all tables,
proofs, prose, acknowledgments/data statement and all 27 references. No fallback
paper was selected. Inspection is complete for this primary, not for the
literature or its cited primaries.

| Retained artifact | Locator / SHA256 |
|---|---|
| Canonical full PDF | `/tmp/yah/dl/01a17150-ed55-71aa-ab8a-e84987b5d2e7/fetch-1792908848742-2c0855c.pdf` |
| PDF SHA256 | `1e6258038100488c57852a7950caff115b69b47f3222eb341e7078c51e9b5af8` |
| Full extracted text | `/tmp/r4-heim-neuhauser.txt` |
| Text SHA256 | `a288a51660b4baf613ed95271b5a04474f3260ad89dfed861e23443f0881708c` |
| Canonical publisher HTML | `/tmp/yah/dl/01a17150-ed55-71aa-ab8a-e84987b5d2e7/fetch-1792908677508-5314543.html` |
| HTML SHA256 | `1fdbff0c965fdee4380d9e9869e17df7ddb014963d9163d927d94ff101a98046` |

PDF coverage: p.1 abstract and definitions; p.2 Theorem 1.1, the sorted-domain
convention and contextual literature; p.3 generating identities, recurrence
and Theorem 2.1; p.4 **all of Table 1**, Theorem 2.2 and the lemma; pp.5–6
entire induction proof and estimates; p.7 final proof remark and **all of
Section 4**, including the historical paragraph, new conjecture and conditional
corollary; pp.8–9 **all of Tables 2–3**; p.10 dates, data statement and full
bibliography. HTML has canonical `/tables/1`, `/tables/2`, `/tables/3` links;
the actual table data used here come from the complete PDF, not missing table
bodies in the article HTML.

### Verified Craig–Pun edges, not reconstructed from metadata

The actual publisher PDF p.10 has **two different Craig–Pun references**:

* **[7]** W. Craig and A. Pun, *Higher order Turán inequalities for k-regular
  partitions*, **Séminaire Lotharingien de Combinatoire 84B, 23 (2020)**.
* **[8]** W. Craig and A. Pun, *A note on the higher order Turán inequalities
  for k-regular partitions*, **Research in Number Theory 7, 5 (2021)**.

The body p.7 cites **[7]** for eventual higher-order inequalities, and
**[8], Remark 1.3** for numerical conjectures and stabilization. Reference [8]
is the publication already associated in ROUND3 with
**arXiv:1911.05264v4**, DOI **10.1007/s40993-020-00228-8**. This does not make
[7] and [8] the same bibliographic item. [7]'s independent full text was not
retrieved in this assignment. ROUND3's arXiv/publisher-body-version limitations
remain unchanged.

The two **complete printed bibliographies** were also compared: exactly **four**
works are shared between the selected HN publisher PDF's 27 references and the
accepted CP v4 PDF's 12 references: CP[3]=HN[10] DeSalvo–Pak; CP[5]=HN[14]
Griffin–Ono–Rolen–Zagier; CP[6]=HN[15] Hagis; CP[8]=HN[24] Nicolas. This is
an exact shared-reference count for these two inspected versions, not an
OpenAlex truncated-reference count or exhaustive literature graph.

The shared object is verified directly in both inspected primary texts:
`p_k(n)` counts partitions of the integer **n**, with **no part divisible by
k**, not partitions with n parts and not k-colored partitions. The p.1
bounded-multiplicity alternative is explicitly an **equinumerosity**, not an
identity of object types. Dong–Ji [11], p.10, is the 2024 *Journal of Number
Theory* 260, 71–102 publication of the accepted distinct-part paper, not
another new selected source.

## 2. Actual objects, boundary conventions, and Lean mapping

All names below are in `Mining.Enumerative.HeimNeuhauserClaims`, file
`Proofs/Sorry/Mining/Enumerative/HeimNeuhauserClaims.lean`, unless qualified.
No original artifact or manifest is changed by this assignment.

The module imports and **reuses unchanged**:

```
CraigPunClaims.KRegularPartitions k n =
  {u : Nat.Partition n // ∀ a ∈ u.parts, ¬ k ∣ a}
CraigPunClaims.kRegularCount k n = Fintype.card (KRegularPartitions k n)
CraigPunClaims.p n = Fintype.card (Nat.Partition n)
```

`Nat.Partition n` is an unordered multiset of **positive** natural parts with
**sum n**. This represents the source's canonically nonincreasing lists without
introducing permutation multiplicity. The finite subtype has exactly the
allowed parts, repetitions of allowed parts are permitted, and size zero has
the unique empty partition. The accepted `kRegularCount_zero`, positivity,
restricted-finset-cardinality bridge, and `kRegularCount_eq_p_of_lt` are
admission-free. This module does **not** replace a specified sequence by an
arbitrary sequence parameter, recurrence, generating product or finite search.
The generic `CompleteBOClassification` is merely a schema, always instantiated
at the actual counts in source statements.

For k=2 these are odd-part objects; distinct-part objects in `DongJiClaims.q`
are **not the same class**. An Euler/Glaisher cardinality bridge is not proved
or assumed here. The parent assigned bridge work elsewhere. Likewise no
quadratic-Jensen equivalence is assumed proved in this module.

| Source variable / clause | Actual encoding |
|---|---|
| k an integer ≥2 | `k : ℕ`, explicit `2 ≤ k`; all stated sizes are natural, no negative-size extension |
| first two sections, `1<a≤b` (p.2) | `SortedPair a b := 2 ≤ a ∧ a ≤ b` |
| `Δ_k=0`, `<0`, `>0` | compare natural **products** with the count at a+b, retaining all three exact comparison directions; no Nat subtraction |
| k=∞ | actual ordinary `CraigPunClaims.p`, not a new arbitrary index value |
| weak log-concavity at n | accepted `WeakLogConcaveAt c n := 0<n ∧ (c(n−1):ℤ)*(c(n+1):ℤ) ≤ (c n:ℤ)^2` |
| first legal neighbor index | n≥1; the n=0 guard is false, avoiding a fictitious truncated predecessor |
| `N_k` is the **smallest** inclusive center cutoff | `IsLeastCenterCutoff (WeakLogConcaveAt (kRegularCount k)) N`; full infinite tail AND exclusion of every smaller natural cutoff |
| `N_∞=26` | `ordinary_minimal_center_cutoff` on actual p, derived from the separately admitted **correct** exception description |
| new k≥30 threshold | `LogConcavityStabilization := ∀ k, 30≤k → IsLeastCenterCutoff ... 26` |
| conditional corollary exceptions | positive n, **failure of the weak** inequality; exact iff with failures for ordinary p, plus explicit odd-1-through-25 version |
| historical higher-order eventuality | actual accepted binomial-weight `jensen`, `Hyperbolic` means all complex zeros real, repeated roots allowed, threshold depends on **both k and degree** |
| historical degree-two numbers | **center** minima 33,58,17 for k=2,3,4, not Jensen **shift** minima 32,57,16 |

The source defines `N_k` after citing eventuality. The new conjecture is
encoded directly as leastness rather than inventing a cutoff function or
computing `Nat.find` from a bounded last failure. This retains both existence
and leastness for all k≥30 without extra admissions about such a function.

## 3. Complete conjecture, conditional consequence and historical inventory

There is **one newly proposed explicit conjecture** in this source, on p.7.
There are **no explicit questions** or separate open-problem requests hidden
in the other nine pages. The conditional corollary is a consequence, not a
second independent open conjecture. Historical/resolved status is separate
from Lean proof status throughout.

| Inventory ID / exact source location | Complete content and source status | Declaration / encoding status |
|---|---|---|
| **HN-C1**, §4 p.7, unnumbered Conjecture | For **every k≥30**, the least inclusive log-concavity center cutoff is **N_k=N_∞=26**; k≥2 ambient. New conjecture in this publisher version. No claim uniform in Jensen degree. | `LogConcavityStabilization`, `logConcavity_stabilization_conjecture`; direct `sorry`, not proved |
| **HN-Cor1**, §4 p.7, unnumbered Corollary | **If the conjecture holds**, for every k≥30 the positive-center exceptions are exactly those for ordinary p, i.e. all odd 1≤n≤25. Does not assert an unconditional exception classification. | `CorollaryExceptionStatement`, `corollary_exception_sets`, `corollary_explicit_exception_set`; checked derivation with explicit conjecture hypothesis; transitive ordinary-fact admission |
| **HN-H-BO**, Theorem 1.1, p.2 | Bessenrodt–Ono 2016: complete ordinary equality/failure tables, all remaining sorted pairs strict. Established historical theorem, not a new conjecture. | `BessenrodtOnoStatement`, `bessenrodtOno_historical`; one complete grouped admission, not one admission per cell |
| **HN-H-BB**, Theorem 2.1, p.3 with Table 1 p.4 | Beckwith–Bessenrodt 2016: for **all 2≤k≤6**, complete E/F tables and remaining strict successes, on 1<a≤b. Established historical theorem. The printed heading says “Bessenroth”; reference [3] correctly identifies Bessenrodt. | `BeckwithBessenrodtStatement`, `beckwithBessenrodt_historical`; checked restriction of admitted all-k classification |
| **HN-T-BO**, Theorem 2.2, p.4, Table 1 | Present established theorem: **all k≥2**, complete classification; rows for 2≤k≤10 and E/F stabilization for k≥10. Preserve sorted convention and symmetric interpretation; see §4 below. | `HeimNeuhauserBOStatement`, `heimNeuhauser_bo_classification`; one grouped admission; `heimNeuhauser_bo_unordered` checked symmetric form |
| **HN-T-BO-iff**, abstract p.1; sufficiency pp.3–4 | **Both actual exception sets** agree with ordinary ones **iff k≥10**, for k≥2. The converse is explicit in the abstract, not silently omitted in favor of a sufficient bound. Established result, not conjecture. | `BOExceptionSetsAgree`, `bo_exception_stabilization_iff`; direct admission |
| **HN-H-ordinary-printed**, §4 p.7, Nicolas [24]/DeSalvo–Pak [10] paragraph | Printed **LC iff n≥25 or n even**, for positive n. Source calls this established historical work, but this exact endpoint is **false** at 25. | `PrintedOrdinaryLCStatement` **only a Prop definition**, never admitted or asserted true; exact counterexample below |
| **HN-H-ordinary-exceptions**, §4 p.7, paragraph before Conjecture | Later source says ordinary exceptions are **all odd 1≤n≤25**, and sets N∞=26. This is the consistent interpretation of the historical ordinary result, separately preserved, not a covert edit of the false iff. | `OrdinaryLCFailure`, `ordinary_logConcavity_exceptions` (admitted correct fact); `ordinary_minimal_center_cutoff` (checked leastness from it) |
| **HN-H-CP-eventual**, §4 p.7, Craig–Pun [7] sentence | Higher-order Turán inequalities hold eventually, for fixed k and order; dependencies are not degree-uniform. Historical/resolved result. | `craigPun_higherOrder_historical`; exact reuse of accepted `kregular_jensen_eventual`, with k≥2,d≥1 and ∃ positive threshold depending on both; no new admission |
| **HN-H-CP-d2-k2**, §4 p.7, “[8], Remark 1.3” sentence, after definition of Nk | Historical conjectural minimum N2=33, corresponding to shift32. Source says k=2 was recently proved by Dong–Ji. | first clause of `HistoricalCraigPunDegreeTwo` / `craigPun_degreeTwo_historical`; direct actual-count admission |
| **HN-H-CP-d2-k3**, same sentence | Historical conjectural minimum N3=58, corresponding to shift57. Selected source calls this compatible with its computations. ROUND2 Dong–Ji claimed verification with details omitted; do not erase that history or claim a Lean proof. | second clause, same grouped declaration |
| **HN-H-CP-d2-k4**, same sentence | Historical conjectural minimum N4=17, corresponding to shift16; same status qualification as k3. | third clause, same grouped declaration |
| **HN-H-DJ2**, §4 p.7, final sentence of historical paragraph; abstract p.1 | Dong–Ji proved the k=2 LC conjecture. Precise recovered tail is weak LC for every **center n≥33**, not a new assertion about cubic minima or a definitional q=p2 identity. | `dongJi_two_regular_historical`; checked projection of the admitted direct-count minimum formulation |

The new cutoff30 conjecture is **not** the already accepted CP-P1 assertion
that for each fixed degree some unspecified K(d) eventually stabilizes the
minimum. It supplies the concrete all-k≥30 cutoff for degree2 and the exact
ordinary center minimum26. There is a relationship through quadratic Jensen
hyperbolicity, not a claim of independent literature novelty or an already
proved Lean bridge. The actual exception-set corollary also contains more than
just repeating `N_k=26`: it classifies all smaller positive centers using count
agreement at the three neighbors.

### Explicit source defect, not silently repaired

Exact integer values, also checked by literal partition iteration:

```
p(24)=1575, p(25)=1958, p(26)=2436
p(25)^2 = 3,833,764
p(24)*p(26) = 3,836,700
signed difference = -2,936
```

Thus p is **not weakly log-concave at 25**, while `25≤25` is true. The printed
iff is refuted. The later odd-1-through-25 exceptions and N∞=26 agree with
this witness. Neither the ordinary false iff nor its consequence at25 is
introduced as a theorem with `sorry`. This does not refute the historical
Nicolas/DeSalvo–Pak result correctly stated with n>25, or the paper's new
k≥30 conjecture.

The old manifest **H1-ordinary-partition-logconcavity** says Chen's historical
ordinary tail for **n>25**, not the false printed iff. The correct
`ordinary_minimal_center_cutoff` supplies that original tail and more. A
ROUND4 recovery may change the old encoding fields/status and append recovery
evidence while preserving its **original ID, statement, location, kind and
old notes verbatim**. Do not replace it with the erroneous n≥25 claim.

## 4. Full Bessenrodt–Ono tables and the symmetry issue

Every row of Table 1 is encoded; the unbounded k2 row is **not** represented
by a finite list. `CompleteBOClassification` includes equality iff E, strict
reverse iff F **and** forward strict iff neither. There is no missing residual
clause or tacit Nat-difference sign convention.

| k | E (equality) | F (strict reverse) |
|---|---|---|
| 2 | (3,3),(3,5),(3,6),(3,7),(3,8),(4,15),(4,16),(4,17),(5,6),(5,7),(5,8) | **(2,b) for every b≥2**; (3,4); (4,b) for 4≤b≤14; (5,5) |
| 3 | (2,2),(3,10) | (2,3),(3,3),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,11),(3,13) |
| 4 | (2,2),(2,3),(2,5),(3,3),(3,4),(4,4) | (2,4) |
| 5 | (2,3),(2,4) | (2,2),(2,5),(3,3),(3,5) |
| 6 | (2,4),(2,5),(2,6) | (2,2),(2,3),(3,3) |
| 7 | (2,5),(2,7),(3,5) | (2,2),(2,3),(2,4),(3,3) |
| 8 | (3,4),(3,5) | (2,2),(2,3),(2,4),(2,5),(3,3) |
| 9 | (2,6),(3,4) | (2,2),(2,3),(2,4),(2,5),(3,3),(3,5) |
| 10 and all larger k | (2,6),(2,7),(3,4) = E∞ | (2,2),(2,3),(2,4),(2,5),(3,3),(3,5) = F∞ |

Theorem 2.2 itself says only **a,b,k≥2**, although p.2 explicitly restricts
the first two sections to **a≤b**, p.3 repeats this, and its E/F tables contain
only sorted pairs. The literal nonsymmetric table reading would falsely call
(k,a,b)=(10,6,2) an unlisted strict success. In fact its product and sum counts
are both **22**. The encoded sorted theorem retains the established domain;
the checked unordered theorem uses **E_k(min a b,max a b)** and similarly F.
This is an explicit resolution of a wording omission, not an assertion that
the table as a subset of ordered pairs is already symmetric. Section 3 reverses
the order convention to b≤a during the proof, which does not change the counts.

## 5. Tables 2–3: preserve bounded observations, not fictitious global proofs

The source reports computation for **2≤k≤100, 1≤n≤1000**. It publishes only
the dots for **2≤k≤35, 1≤n≤45**. No dataset or code for the larger search is
provided (data are available on request, p.10). The source's k3 prose says all
odd 1≤n≤57; this is retained within the stated search window in
`ReportedThreeRegularWindowStatement`, not silently proved for all n.

`ReportedLCFailureRow` encodes **all 34 published columns, every dot**.
`ReportedLCWindowStatement` ties this complete data table to the actual count
on precisely its printed finite domain. These two window statements are
**propositions only**, not admitted theorems or claimed global minima. Compact
transcription below uses `odd≤m` to mean positive odd n≤m, always restricted
to the **printed n≤45 window**:

| k | Published failing n in 1..45 |
|---|---|
| 2 | 2,4,8,11,13,14,16,17,19,20,23,26,29,32 |
| 3 | odd≤45 (prose extends to odd≤57 within the 1000 search) |
| 4 | 1,4,8,11,13,16 |
| 5 | odd≤41 |
| 6 | odd≤11 |
| 7 | odd≤35 |
| 8 | 1,3,5,7,11,13,17,19 |
| 9 | odd≤33 |
| 10 | odd≤19 |
| 11 | odd≤31 |
| 12 | odd≤21 |
| 13 | odd≤31 |
| 14 | odd≤19 plus23 |
| 15 | odd≤29 |
| 16 | odd≤25 |
| 17 | odd≤29 |
| 18 | odd≤25 |
| 19 | odd≤29 |
| 20 | odd≤25 |
| 21 | odd≤29 |
| 22 | odd≤25 |
| 23 | odd≤25 plus29 |
| 24,25,26 | odd≤25 |
| 27 | odd≤25 plus27 |
| 28 | odd≤25 |
| 29 | odd≤25 plus29 |
| 30,31,32,33,34,35 | odd≤25 |

Extraction of the PDF dot coordinates was cross-checked with the full text
and exact DP; **all 1530 cells** agree in the bounded semantic check. That is
not a proof of either window proposition in Lean, the n≤1000 report, a
universal tail, or a globally least cutoff. It establishes no sharpness for
30 as a threshold in k; the conjecture claims a sufficient threshold30, not
that every k<30 has a different minimum (e.g. some listed smaller k already
look ordinary in this finite window).

## 6. Other precise established/support facts: inventory boundary

These are read and retained as source facts, **not additional conjectures** or
silently weakened replacements for the selected conjecture:

* pp.1–2: the ordinary/regular partition definitions, Glaisher equinumerosity
  with multiplicity≤k−1, k2 odd/distinct equinumerosity, `p_k(n)=p(n)` when
  k>n, and `p∞:=p`. The actual count and below-k equality are already covered
  by accepted CP definitions/support; multiplicity/equinumerosity bridges are
  not new proofs here.
* p.2 equation (1.1): `Δ(a,b)=α(a)α(b)−α(a+b)>0` for positive integer
  sequences, with α(0)=α(1)=1 for the intended partition families. No theorem
  about an arbitrary sequence substitutes for a partition assertion.
* p.3: `Σ p_k(n)q^n = Π_(m≥1) (1−q^(km))/(1−q^m)`, odd-part rewrite for
  k2, exponential expression with `g_k(m)=σ(m)−kσ(m/k)` and `σ(x)=0` for
  non-natural x, and `n p_k(n)=Σ_(ℓ=1)^n g_k(ℓ)p_k(n−ℓ)` with initial1.
  No formal/analytic convergence regime is specified in that display; no
  unproved product/recurrence equivalence is used as the Lean count definition.
  These identities are not separately formalized in this batch.
* p.4 lemma (3.1): `g_k(n) ≤ n(1+ln n)` and
  `p_k(n)>2^(sqrt(2n/3+9/4)−7/2)` (k≥2); p.5 remark gives
  `p_k(n)≥2^(floor(sqrt(2n/3+9/4)−1/2)−2)`. Their injection via bounded
  multiplicity submultisets and filling with ones was read. Real analytic
  bound formalization is outside this statement batch, not a claimed theorem.
* pp.5–7: induction setup A=2,B=10,N0=2938 for k>3, splitting L and R,
  estimates (3.2) and (3.3), positivity for a≥1470, reduction to finitely many
  k,n≤N0, and remarks k2: A3,B22,N0=3662; k3: A2,B17,N0=3776. The paper
  reports PARI/GP base computation but does not supply its executable/data.
  These are proof-support steps for the classified established theorem, not
  separate open assertions, and are not admitted as individual Lean results.
* p.2 contextual bibliography mentions combinatorial alternate proofs, colored
  partitions, rank-residue classes, spt, A-partitions, plane partitions and
  polynomial extensions, and pp.2–3 mention other asymptotic/LC results.
  No exact full parameterized conjecture/question is stated for those other
  objects here. They are not reconstructed from citation titles or incorrectly
  counted as omitted newly proposed conjectures.

## 7. Scoped semantic dedup and recommended manifest handoff

Read before implementation: `Round3Review.md`, all current local manifest
claims, `CraigPunInventory.md`, actual accepted `CraigPunClaims.lean` and
`DongJiClaims.lean`. No claim of whole-repository absence is made here. The
parent separately searched `Proofs/Enumerative` and
`Proofs/Sorry/Enumerative` for the actual regular/ordinary partition and
BO/LC/Jensen families; its reported hits were unrelated regularity/general
sequence results, besides the already reused ordinary count representation.
OEIS and wider citation searches are owned by the parent. Absence of an OEIS
identifier is not evidence that a mathematical assertion is absent.

**Proposed source-local IDs are new within the inspected local manifest.**
Recommended record payloads (all Lean files are this module; prefix namespace
`Mining.Enumerative.HeimNeuhauserClaims.`):

| Suggested ID / record role | Exact clause / source location | Recommended status and declaration / dedup |
|---|---|---|
| `HN-C1-LC-stabilization-30` / **conjecture** | §4 p.7 Conjecture: ∀k≥30, least inclusive LC center cutoff of actual p_k is26 | `formalized_sorry`; `logConcavity_stabilization_conjecture`; effective degree2 refinement of CP-P1, **not duplicate** |
| `HN-H-CP-eventual` / historical **conjecture**, resolved in source | §4 p.7 Craig–Pun[7] sentence: ∀k≥2,d≥1, ∃ positive N(k,d), ∀shifts n≥N, actual Jensen polynomial hyperbolic | `duplicate`; `craigPun_higherOrder_historical`; same eventuality as **CP-C1**, transitive sorryAx |
| `HN-H-CP-d2-k2` / historical **conjecture** | §4 p.7 [8] Remark1.3 sentence: actual p2 least center33 | `duplicate`; first clause `craigPun_degreeTwo_historical`; **CP-T-d2-k2**, shift32↔center33 (semantic relationship; bridge not proved here); source reports DJ resolution |
| `HN-H-CP-d2-k3` / historical **conjecture** | same: actual p3 least center58 | `duplicate`; second clause same declaration; **CP-T-d2-k3** and LC clause of **DJ-H4-CraigPun-kregular-minima**; historical claimed verification/details omitted preserved |
| `HN-H-CP-d2-k4` / historical **conjecture** | same: actual p4 least center17 | `duplicate`; third clause same declaration; **CP-T-d2-k4**, same DJ-H4 qualification |
| `HN-H-DJ-two-regular` / historical resolved **conjecture** | §4 p.7 Dong–Ji[11] sentence: ∀center n≥33, actual p2 weak LC | `duplicate`; `dongJi_two_regular_historical`; LC component of **DJ-H3-CraigPun-cp1** and CP history, using equinumerosity at mathematical level but **no assumed object identity** |

Additional **source-fact records** must not be mislabeled newly proposed
conjectures merely to increase a ledger count:

* `HN-Cor1-exception-sets` — §4 p.7 conditional Corollary; declaration
  `corollary_exception_sets`, explicit version `corollary_explicit_exception_set`;
  only a **conditional checked consequence**, with transitive sorryAx through
  ordinary facts. If recorded in a conjecture-only ledger, preserve that it is
  a dependent clause of HN-C1, not an independent conjecture or admission-free
  `proved` record.
* `HN-H-ordinary-printed-25` — §4 p.7 early iff; **refuted**, declaration
  **`PrintedOrdinaryLCStatement` (a definition)**. Preserve exact literal
  n≥25-or-even and the above exact count witness. This is a false historical
  attribution/formulation, not a new open conjecture. A definition is the
  correct artifact for a refuted proposition; no false theorem was admitted.
* `HN-H-ordinary-exceptions` — §4 p.7 later explicit exceptions and N∞;
  declaration `ordinary_logConcavity_exceptions` and minimum helper; known
  historical/resolved, admitted here. The tail subclause recovers the old
  **H1-ordinary-partition-logconcavity**; the full iff/leastness statement is
  stronger than its old n>25 sufficient-tail wording, so do not call the full
  classification an identical duplicate.
* `HN-H-BO`, `HN-H-BB`, `HN-T-BO`, `HN-T-BO-iff` — exact established facts and
  declarations in §3, not conjectures. All clauses are fully encoded; historical
  encoding coverage is **not** blocked for lack of a table representation.
* `HN-O-LC-tables` / `HN-O-LC-k3-window` — bounded observations in §5;
  exact proposition definitions, **statement-only**, not Lean proofs or
  global conjectures.

The current ledger permits `kind` only `conjecture`, `question`, `problem`.
Do not invent a new schema kind or represent an established theorem as a new
open conjecture. The parent may retain these source facts in inventory/notes
or explicitly marked historical/conditional records according to its ledger
policy. No manifest was mutated in this child assignment.

## 8. Checked status, ownership, and durable next actions

Current module: **31 declarations =18 definitions +13 theorems**.
**Six** direct source-claim admissions, **seven** checked theorem bodies with
transitive admitted dependencies; **no new admission-free theorem proof** is
claimed. All18 definitions are free of sorryAx, including the false statement
and finite data predicates; all13 theorems have sorryAx transitively. Every
local named declaration has an executed `#print axioms` audit. No universal
conjecture, historical analytic theorem, global finite-table tail, or bridge
was proved by the bounded computation. `HeimNeuhauserLeanChecks.md` gives
commands, diagnostics, exact tests and the full dependency classification.

Artifacts owned by this assignment: `HeimNeuhauserClaims.lean`,
`HeimNeuhauserInventory.md`, `HeimNeuhauserLeanChecks.md`, and, at the parent's
explicit durability request, `HeimNeuhauserChecks.lean` plus
`HeimNeuhauserSourceExperiments.py`. Generated oleans are
removed before finalization. The parent owns manifest integration, final
experiments, wider semantic/OEIS search and independent review. No revision
operation or root configuration change is performed.

Durable frontiers:

1. **HN-F1-effective-tail30**: p.7 Conjecture, actual `LogConcavityStabilization`.
   Prove the infinite tail for all k≥30; use p25 failure and below-k equality
   to prove leastness. Finite observed exceptions do not discharge the tail.
2. **HN-F2-source-erratum25**: p.7 first historical paragraph versus later
   exceptions; retained proposition and exact witness. Check the original
   Nicolas/DeSalvo–Pak theorem if a bibliographic erratum record is needed;
   never admit the false endpoint or rewrite its history.
3. **HN-F3-BO-proof**: pp.4–7 full classification and abstract iff. Formalize
   the recurrence/injection estimates or a combinatorial proof and certify
   finite base cases; source's unprovided PARI/GP assertion is not executed data.
4. **HN-F4-window-certification**: Tables2–3 and k3 prose: finite source tables
   have exact count-linked proposition definitions. Kernel enumeration could
   prove the finite windows, but would still not prove the conjecture.
5. **HN-F5-history-bridges**: accepted CP quadratic Jensen bridge and Euler
   count bridge (assigned elsewhere); after those, replace direct historical
   count admissions by checked translations without changing source meanings.
