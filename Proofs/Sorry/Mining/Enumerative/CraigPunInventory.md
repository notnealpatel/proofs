# Craig–Pun: complete source inventory and definition audit

## 1. Selected version, coverage, and publication limits

William Craig and Anna Pun, **A Note on the Higher order Turán inequalities for
k-regular partitions**, **arXiv:1911.05264v4**, revised **20 August 2021** (first
submitted 13 November 2019). Stable selected locator:
<https://arxiv.org/abs/1911.05264v4>. Published citation: *Research in Number
Theory* **7**, article 5 (2021), DOI
<https://doi.org/10.1007/s40993-020-00228-8>. The author research-page association
and landing/version metadata are handled by the parent research record.

Primary TeX, read **in full**, including the large preamble:

```
/tmp/yah/dl/01a17150-ed55-71aa-ab8a-e84987b5d2e7/arXiv-1911-05264/main.tex
989 logical lines (988 LF separators; no terminal newline)
SHA256 917d2a8fcfc85ecdd7080a0b6837c718142eca3615cd537347f8f88815cab379
```

Coverage: lines 1–790 preamble/macros; 791–813 title/authors/abstract;
815–900 all introduction, historical conjectures, definitions, main conjecture,
results and **both complete remarks**; 902–923 Pólya–Jensen method and typo
remark; 925–936 Hagis asymptotics; 938–976 full main proof; 978–989
acknowledgments and bibliography directive. The fetched source does not contain
`citation.bib`. This does **not** leave the bibliography unread: the complete
8-page v4 PDF was also read, including all twelve references on pp.7–8:

```
/tmp/yah/dl/01a17150-ed55-71aa-ab8a-e84987b5d2e7/fetch-1792907059726-c80ad8f.pdf
extracted text: /tmp/craigpun-v4-pdf.txt
```

The PDF explicitly prints `arXiv:1911.05264v4 [math.NT] 20 Aug 2021` on p.1.
It confirms the unnumbered main conjecture on p.3, **Remark 1.3** and its table
on p.4, and the full bibliography. Source `William Criag` at line 799 and PDF
headers is a spelling error, not a different author.

Publisher HTML was read in full (using Python's standard-library HTML parser;
`bs4` was unavailable):

```
/tmp/yah/dl/01a17150-ed55-71aa-ab8a-e84987b5d2e7/fetch-1792906720550-c102310.html
1930 lines
SHA256 ee774226f70b2673a5ad11144e4016fe132f139bfe1fd993c67d6175f06e7c2d
```

**It is a subscription preview, not the full published paper.** It contains the
abstract, bibliography, author/publication information and access UI, not the
body or table. Its abstract says cubic Jensen hyperbolicity for shift **n≥95**;
v4 TeX/PDF abstract says **n≥94**. v4 introduction line 823 mentions simple
roots at n≥95 and also N(3)=94, so those are not silently merged into one
leastness claim. Published received/accepted/published dates displayed are
15 June 2020 / 17 November 2020 / 3 January 2021. The publisher bibliography
agrees in identifying the twelve cited works; the available preview does not
permit a line-by-line body-version comparison. No equivalence of the published
and arXiv body text is claimed.

## 2. Exhaustive conjecture/problem inventory for the inspected v4

This is complete inspection of **this source**, not exhaustive literature
coverage. All conjectural mathematical statements appearing explicitly in its
narrative are listed, including historical/resolved statements and qualified
prose. The core inventory has three historical conjecture groups, one main
unnumbered conjecture, twelve table cells, two precise prose suggestions and
one separately qualified possibility. No later open-problem/conjecture section
is hidden in §2: that section gives the method, asymptotics and proof.

All Lean names below are in `Mining.Enumerative.CraigPunClaims`, in
`CraigPunClaims.lean`. **Every mathematical conjecture proof remains admitted.**
Compilation is statement/elaboration evidence, not resolution of the conjecture.

| ID / exact location | Source assertion and modality | Lean / status |
|---|---|---|
| CP-H1, §1 line 823, PDF pp.1–2 | Chen conjectured ordinary p satisfies the displayed **weak cubic** at every **center n≥95** | `chen_cubic_historical`; historical, reported proved by Chen–Jia–Wang, admitted here |
| CP-H2, §1 line 823, PDF p.2 | For **each d≥4**, there is a **positive** N(d) such that every Jensen **shift n≥N(d)** has only real roots | `chenJiaWang_jensen_historical`; historical, reported proved by GORZ, admitted here |
| CP-H3, §1 line 855, PDF p.3 | Sloane: distinct-part partitions are log concave for sufficiently large center n | `sloane_distinct_eventual_historical`; historical, paper claims proof, admitted here on accepted `DongJiClaims.q` |
| CP-C1, unnumbered `conjecture*`, lines 859–861, PDF p.3 | For **fixed k≥2 and d≥1**, ∃ positive N_k(d), ∀ shifts n≥N_k(d), J is hyperbolic | `kregular_jensen_eventual`; resolved by source Corollary 1.2, admitted here |
| CP-T, Remark 1.3 lines 881–891, PDF p.4 | Twelve **minimal natural inclusive shift cutoffs**, table below | `JensenCutoffTable` and `kregular_jensen_minimal_table`; conjectural numeric minima in this source, admitted here |
| CP-P1, Remark 1.3 line 893, PDF p.4 | “suggests that for any fixed d, N_k(d)=N(d) for all sufficiently large k” | `cutoff_stability_conjecture`; precise prose suggestion, admitted, with explicit minimum normalization below |
| CP-P2, same paragraph | “for k fixed … in particular, it seems likely that N_k(d)/N(d) is bounded … as d→∞” | `cutoff_ratio_eventually_bounded_conjecture`; ∀ fixed k≥2, ∃ C,D, ∀ d≥max(1,D), ratio≤C; admitted |
| CP-P3, same parenthesis | “**(and possibly converges)** as d→∞” | `cutoff_ratio_possible_convergence_candidate`; qualified candidate only, ∀ fixed k≥2, ∃ real L, Tendsto ratio atTop (nhds L); separate admission, not upgraded to a firm source assertion |

### All twelve table cells (no dropped degree-four row)

Each entry is `IsLeast {M : ℕ | ∀ n≥M, Hyperbolic (jensen (kRegularCount k) d n)} N`.
The theorem quantifies over the exact graph `JensenCutoffTable k d N`, not a
weaker single maximum cutoff.

| d | k=2 | k=3 | k=4 | k=5 |
|---|---:|---:|---:|---:|
| 2 | 32 | 57 | 16 | 41 |
| 3 | 120 | 184 | 63 | 136 |
| 4 | 266 | 390 | 137 | 294 |

For **every cell**, leastness includes the infinite tail plus exclusion of all
smaller natural cutoffs. The table does not give predecessor-failure
certificates; a finite last-failure experiment would establish neither global
tail nor global minimality. The parent owns independent exact bounded
experiments, including neighboring indices. No bounded output is used as a
proof in this module.

### Precise versus vague prose; other background

* “will grow like N(d)” is vague in isolation. Its immediately specified
  consequence, eventual boundedness of the ratio, is encoded. It is **not**
  replaced by ratio→1, Θ with a two-sided positive bound, a rate, or a bound
  uniform in k.
* “any conjecture or theorem about N(d) ought to have an analog” gives no
  specified proposition or mathematical output. Retained as a research
  heuristic, **not** turned into a vacuous existential theorem about functions.
* Remark 1.4 (lines 896–898, PDF p.4) explicitly rejects the tempting general
  claim that Turán inequalities hold for **all** modular eta-quotients. It
  notes necessary eventual nonnegative Fourier coefficients and a pole at some
  cusps for the method. This is not an additional endorsed conjecture with
  specified quantifiers. No theorem asserting it is introduced.
* RH in lines 817, 829 and 905 is a famous **background conjecture**, linked to
  Jensen polynomials for a zeta-derived sequence. It is inventoried as
  out-of-enumerative-scope motivation, not a new conjecture proposed here.
* Cited established results (ordinary LC n≥25; cubic simple roots n≥95;
  GORZ eventual ordinary Jensen hyperbolicity; Larson–Wagner minima for d≤5
  and bounds in other degrees; Hagis asymptotics; the renormalized-Hermite
  convergence theorem) are not relabeled new conjectures. Only ordinary
  eventuality is separately admitted as `ordinary_jensen_eventual` to justify
  the actual ordinary minimum used in the prose conjectures. The analytic
  theorems and their proofs are not formalized in this statement batch.
* The cited-source typo remark in lines 920–922 / Remark 2.2 is about the
  logarithm condition in GORZ, not an additional conjecture.
* The body contains no further explicit questions or open problems. Bibliography
  titles identify leads, not statements reconstructed from metadata.

### Recovered Dong–Ji historical items (separate from new-source inventory)

The accepted `DongJiInventory.md` records earlier historical items as blocked
for missing Craig–Pun primary evidence. This batch retains that history and
supplies the following **additional** declarations; it does not edit old IDs or
invent proof bridges. Source primary evidence is Craig–Pun equation (1.1),
Remark 1.3 and the table; earlier Dong–Ji locators are as recorded in that
inventory.

| Earlier item / source | Recovered faithful declaration | Shift/center map |
|---|---|---|
| Dong–Ji historical ordinary cubic | `chen_cubic_historical`: weak signed cubic at every center n≥95 | identical positive-center convention; retains old DJ-H1 ID |
| Dong–Ji historical ordinary order d≥4 | `recovered_dongJi_order_d`: ∃positive N, ∀n≥N, ordinary J^(d,n−1) hyperbolic | checked reindexing from `chenJiaWang_jensen_historical`, witness N+1; transitive sorryAx, not a new admission-free tail proof |
| Dong–Ji `cp-1`, paper.tex 141–146, proof 1047–1171 | `recovered_dongJi_cp1`: both `∀n≥33, LC_q(n)` **and** `∀n≥121, cubic_q(n)` | Craig–Pun k=2 shifts 32,120 become centers 33,121; stated directly on q, **no assumed Euler object equality** |
| Dong–Ji §6 1177–1181, LC minima | `recovered_dongJi_logConcavity_minima`: least inclusive center cutoffs **58,17,42** for k=3,4,5 respectively | shifts **57,16,41** plus one |
| Same, cubic minima | `recovered_dongJi_cubic_minima`: least inclusive center cutoffs **185,64,137** for k=3,4,5 respectively | shifts **184,63,136** plus one |
| Same, cumulative six-clause DJ-H4 item | `recovered_dongJi_all_minima`: conjunction of all three LC and all three cubic minimum clauses above | checked conjunction only, transitively sorryAx-dependent through both direct minimum admissions |

The original cumulative manifest IDs DJ-H1 through DJ-H4 are retained with
unchanged statements, locations and kinds. Their original notes remain exact
prefixes; a labeled ROUND3 recovery suffix records blocked→formalized_sorry
and the new matching declaration. The old accepted inventory files remain
byte-identical historical snapshots, not live lists of current blockers.

The six center minima are over all natural cutoffs. Because the center
predicates include `0<n`, cutoff zero automatically fails, so this agrees with
leastness over positive centers. They retain weak inequalities. They are
**direct admissions**, not consequences claimed proved from the Jensen table:
that would require the full quadratic/cubic real-root/discriminant bridges,
and for k=2 also Euler's count identity. The kernel-checked `_shift` lemmas
only verify the algebraic index substitution `center = shift+1`.

Dong–Ji describe cp-1 as confirmed and the six k=3,4,5 minima as verified by a
similar argument with details omitted. Source-local historical status,
primary-recovery evidence, Lean encoding and Lean proof status remain separate.
This does not resolve Dong–Ji's all-k methodological research prompt or its
incompletely restated Chen p/spt invariant conjectures.

## 3. Source-to-definition map and conventions

### Combinatorial objects and counting domains

Line 823: p(n) is the number of ordinary partitions of the integer n, and
p(0)=1. `p n := Fintype.card (Nat.Partition n)` uses exactly the existing
ordinary representation in `Candidates.EulerPentagonalRecurrence`. That file
was inspected, but is not imported just for its anonymous cardinality formula.

`Nat.Partition n` is a **multiset of positive natural numbers with sum n**.
It represents unlabelled unordered partitions; repeated parts are ordinarily
allowed; n is **size**, not number of parts. Its standard `Fintype` is built
from the surjection of finite compositions to partitions. A subtype of this
finite type is finite. Proof irrelevance prevents duplicate subtype witnesses.
The empty partition gives the unique ordinary size-zero object.

Lines 851–855: `KRegularPartitions k n := {p : Nat.Partition n // ∀ a∈p.parts,
¬ k∣a}`, and `kRegularCount` is its `Fintype.card`. This is **no part divisible
by k**, not multiplicity less than k, not k-core partitions, not colored
partitions, and not the old q-ary power-of-base family. The source counts have
k≥2. The auxiliary definition is total at k=0,1, but no conjecture quantifies
over those parameters. `kRegularCount_eq_restricted_card` proves the exact
bridge to mathlib's `Nat.Partition.restricted` finset. There is no unverified
DP replacing the class count.

The source's equinumerosity with partitions whose part multiplicities are at
most k−1 is **not** an identity of object classes. At k=2, odd-part partitions
allow `(1,1,1)` of size 3; distinct partitions do not. `DongJiClaims.q` is
reused directly for Sloane and recovered cp-1. **No theorem equating the odd and
distinct object classes, and no admitted Euler bridge, is introduced.** A count
bijection remains a separate possible support frontier.

Admission-free semantic checks in the module establish:

* exact finite-class/cardinality bridge;
* `kRegularCount k 0 = 1` for every k;
* actual all-ones witness and strictly positive count for every n and k≥2;
* below k, `kRegularCount k n = p n`, by an explicit equivalence forgetting
  and restoring the vacuous restriction. This proves the observation in
  Remark 1.3 instead of assuming it.

### Jensen polynomial and hyperbolicity

Equation **(1.1)**, TeX 825–827 / PDF p.2:

```
J_a^(d,n)(X) = ∑_{j=0}^d choose(d,j) a(n+j) X^j.
```

`jensen a d n : Polynomial ℝ` uses `Finset.range (d+1)`, `Polynomial.C`, casts
of `Nat.choose d j` and of **actual natural counts**, and `X^j`. The generic
helper is instantiated with p, kRegularCount k or accepted q in every claim;
it is not a universally quantified arbitrary sequence standing in for them.
`jensen_coeff` proves the exact formula for every coefficient, including zero
outside j≤d. `kregular_jensen_coeff_top_pos` proves the coefficient of X^d
strictly positive on the intended k-domain. Thus these polynomials are not
zero or degree-dropped; together with outside-support vanishing their degree
is exactly d (no separate `natDegree` theorem is needed by the statements).

`Hyperbolic f := ∀ z:ℂ, Polynomial.aeval z f = 0 → z.im=0` is a genuine
all-complex-zeros condition for real coefficients. It **permits repeated
roots**. A predicate inspecting only `f.roots` over ℝ could miss complex roots
and is not used. This predicate rejects the zero polynomial (take z=i) and
accepts nonzero constants; those conventions matter for generic definitions,
though the intended Jensen polynomials have positive top coefficient.

The source Hermite paragraph, lines 839–847 / pp.2–3, conflates **positive
definiteness** (strict) with hyperbolicity allowing repeated roots; `(X−1)^2`
is a simple counterexample to that strict equivalence. The module does **not**
copy that false strengthening, and does not define hyperbolicity as simple
roots or strict positive definiteness. The nearby explicit definition “all
of its roots are real” and the main conjecture determine the encoding.
The separately reported simple-root theorem at shift 95 is not silently
weakened into an encoded theorem: it is background outside this conjecture batch.

### Centers, signed arithmetic, strictness and minima

`WeakLogConcaveAt a n` includes **0<n** and the weak inequality
`a(n−1)*a(n+1) ≤ a(n)^2`. `CubicTuranAt a n` includes **0<n** and exactly
line 821's expression

```
(a(n)*a(n+1) − a(n−1)*a(n+2))²
 ≤ 4*(a(n)² − a(n−1)*a(n+1))*(a(n+1)² − a(n)*a(n+2)).
```

All counts are cast to **ℤ before subtraction**, preserving signs. Only the
index n−1 is natural subtraction, guarded by a positive center; all claimed
explicit centers exceed zero. Neither weak inequality is silently replaced
by a strict one. A cubic weak inequality by itself is not an unproved
all-degree real-rootedness assertion.

`JensenTail a d N := ∀ n:ℕ, N≤n → Hyperbolic (jensen a d n)` is inclusive
in the **shift**. `IsLeastJensenCutoff` is `IsLeast` of that exact subset of ℕ,
including possible cutoff 0. `jensenTail_mono` proves monotonicity in the
boundary. Main existence claims require a **positive witness**, which does
not imply the actual minimum is positive. In particular the ordinary
degree-one minimum is 0, whereas the introduction's N(1)=1 is a sufficient
positive threshold. Intro N(2)=25 is likewise not silently made a minimum.

`ordinaryCutoff` and `regularCutoff` use `Nat.find` **after** admitted global
existence. `ordinaryCutoff_isLeast` and `regularCutoff_isLeast` are kernel-
checked uses of `Nat.find_spec` / `Nat.find_min'`, but **transitively contain
sorryAx**. They are not independently proved eventuality. Outside k≥2,d≥1,
auxiliary cutoff definitions are extended by 0; no claim relies on that
extension. Table claims use `IsLeast` directly and are not justified by these
helpers or by finite data.

### Quantifiers, ambiguities and asymptotic modality

* The main printed conjecture quantifies a positive `N_k(d)` and ends with
  `n≥N(d)` (omitting subscript k). The encoding reads the concluding symbol
  as the bound `N_k(d)`, justified by the preceding variable, Corollary 1.2,
  and Remark 1.3. The literal typo is preserved here rather than represented
  as a free/uniform ordinary N(d).
* For fixed d≥1, `∃K, ∀k, 2≤k → K≤k → regularCutoff k d = ordinaryCutoff d`.
  K may depend on d. This normalizes the prose ordinary N(d) to the **least
  natural shift** just like N_k(d), rather than to arbitrary sufficient intro
  values. The prose otherwise leaves its normalization implicit; this explicit
  interpretation is the meaningful minimum-to-minimum comparison, not a
  claim that the text formally defined its ordinary function everywhere.
* For each fixed k≥2, the ratio bound is `∃C:ℝ, ∃D:ℕ, ∀d≥max(1,D), ratio≤C`.
  The bound is **eventual**; C and D can depend on k. Since ratios are
  nonnegative, an upper bound is an absolute bound. No numerical C, uniform
  bound in k, least C, growth rate or positive limit was manufactured.
* `cutoffRatio k d` uses **real division** of actual minima, not natural
  truncated division. The denominator is 0 at degree 1 (and the unused
  extension at 0), so real totalized division defines those finitely many
  entries as 0. This does not change an atTop statement. The module does not
  assert or prove denominator positivity for all d≥2; formalizing an explicit
  positivity tail is a useful separate support frontier if one wants to avoid
  totalized-division conventions altogether. The source gives no low-degree
  ratio values or zero-denominator convention. There is no arbitrary freely
  chosen cutoff-function pair making boundedness vacuous.
* Possible convergence is a **separate qualified candidate**, with
  `∃ L:ℝ, Tendsto (cutoffRatio k) atTop (nhds L)` for each fixed k≥2. A finite
  real L may depend on k; neither L=1 nor L uniform in k is claimed.

## 4. Durable frontier / next actions

1. Prove the twelve global Jensen tails and minimality certificates for the
   actual k-regular cardinalities; finite last failures alone are insufficient.
2. Prove Euler's cardinality bridge `kRegularCount 2 n = DongJiClaims.q n`
   through the correct bijection, not equality of object classes.
3. Formalize quadratic/cubic discriminant equivalences under the actual count
   positivity hypotheses; then derive (rather than directly admit) recovered
   cp-1 and the six center minima from the table and Euler's count bridge.
4. Replace admitted ordinary and regular eventuality with the cited GORZ and
   Craig–Pun analytic arguments. The §2 asymptotic proof has not been checked
   in Lean; its transcription would need a separate analytic audit (including
   the printed upper summation index k in equation (2.3), not silently d).
5. Establish ordinary denominator positivity eventually, and degree-one
   minima directly, if strengthening the asymptotic support API. Current ratio
   claims use explicitly documented real totalization at zero.
6. Read a legitimately accessible full version of record before asserting
   published-body agreement; current publisher access is preview only.
7. Pursue the three asymptotic suggestions at their actual fixed-parameter
   strength; do not manufacture uniform bounds or promote “possibly” to a
   firm source assertion. Track the vague general-analogy heuristic separately.

The parent owns dedup, OEIS, citation graph, manifest integration and bounded
experiments. No absent identifier is treated as absent mathematics here, no
old inventory/history was erased, and no repository-wide novelty claim is made.
