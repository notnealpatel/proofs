# Dong–Ji inventory: distinct partitions and higher Turán inequalities

## 1. Scope, primary-source identity, and coverage

**Selected new primary:** Janet J.W. Dong and Kathy Q. Ji, *Higher Order Turán Inequalities for the Distinct Partition Function*, **arXiv:2303.05243v1**. Pinned locator: <https://arxiv.org/abs/2303.05243v1>.

The supplied source is `/tmp/yah/dl/01a17150-ed55-71aa-ab8a-e84987b5d2e7/arXiv-2303-05243/paper.tex`:

- **1,294 lines; 72,493 bytes; CRLF line endings**;
- **SHA-256:** `d235195335f1ba8d7677d8a2e5415c354f1cbf70eb6768433ba9d085d7b31a64`;
- title at lines 76–78, authors at 81–91, abstract at 94–101;
- the TeX does not embed an arXiv version or submission date.

The accessible landing page <https://arxiv.org/abs/2303.05243> was fetched successfully (HTTP 200) and retained at `/tmp/yah/dl/01a17150-ed55-71aa-ab8a-e84987b5d2e7/fetch-1792905487998-9326de2.html`. It identifies **v1, submitted Thu, 9 Mar 2023 13:26:54 UTC**, and lists no later arXiv revision. Its title, authors, and abstract agree with the supplied TeX. The association of these bytes with v1 rests on the supplied arXiv-source provenance and this metadata agreement, not an internal version marker. The landing page also lists **J. Number Theory 260 (2024), 71–102**. That journal text was **not retrieved or inspected**; no claim below is an inventory of the journal version or of subsequent literature.

### Ordered reading ledger

I read the complete source in ascending line order in six contiguous, nontruncated blocks: **1–240, 241–480, 481–720, 721–960, 961–1200, 1201–1294**. This includes:

| Lines | Material covered |
|---|---|
| 1–104 | Preamble, theorem counters, commented packages, title/authors, abstract |
| 105–214 | §1 introduction, definitions, historical conjectures, `cp-1`, analytic theorem statements, organization |
| 215–543 | §2 Bessel/Gamma bounds and complete proofs, including polynomial coefficient estimates |
| 544–812 | §3 Chern's theorem, definitions, table, commented error estimates, both complete proofs |
| 813–1046 | §4 complete proof of `thm-B`, rational/polynomial estimates |
| 1047–1172 | §5 Jia's lemma and proof of `cp-1`, including asserted finite checks |
| 1173–1200 | §6 all concluding prose, historical cutoff claims, unified research prompt, invariant definitions, final conjecture |
| 1201–1294 | Acknowledgment, complete bibliography and end of document |

The initial terminal rendering replaced some legacy-encoded Chinese comments by replacement characters. I subsequently decoded the **entire file successfully as GB18030**, and inspected every non-ASCII line: 2, 4, 6, 10, 11, 13, 612–615. They concern package loading/math formatting and the word “if” in commented case distinctions. Thus no comment text remains unreadable in this inspection. Lines 608–617 are a commented asymptotic-error display, not a conjecture. There are no source `input`/`include` dependencies, appendices, or footnotes to leave uninspected. A post-reading keyword/environment scan checked the inventory; it did not substitute for the ordered reading.

**Paper-wide result:** two active `con` environments (one historical and proved here, one final current-source conjecture with three clauses), one explicit prose research prompt, and four other historical conjecture groups, one of which concerns both `p` and `spt` and is split below for status fidelity. There are **no explicit question environments or additional interrogative/open problems** in the proofs or bibliography. Cited titles mentioning conjectures do not supply further mathematical statements.

This file is a new, independent inventory. `PaperInventory.md`, existing claim files, `manifest.json`, and all other round-1 artifacts remain untouched. No Lean code, computational verification, or new proof is claimed here.

## 2. Definition and quantifier map

The shorthand below is editorial notation for faithful transcription, not new source notation unless a source label is given.

### 2.1 The actual partition objects

- **Ordinary partitions `p(n)`** (§1, lines 126–129): finite lists of nondecreasing positive integers summing to `n`; order of the parts is not counted as an extra choice. Repeated parts are allowed. A finite multiset/partition representation is appropriate, not arbitrary compositions.
- **Distinct partitions `q(n)`** (§1, lines 131–140): the same objects with no repeated part. Equivalently one may count finite subsets of the positive integers with sum `n`; proving the representation equivalence is a downstream obligation, not a license to replace `q` by an unconstrained sequence. The displayed generating function is
  
  `Σ_{n≥0} q(n) z^n = ∏_{j≥1}(1+z^j) = ∏_{j≥0}(1-z^(2j+1))⁻¹`.
  
  Here `z` is an editorial name for the source's generating-function variable, also printed `q`; it is not the counting function. The empty partition supplies `q(0)=1` (also the constant coefficient); the single-part partition `(n)` gives `q(n)>0` for every positive `n`. The natural ambient index is `n ∈ ℕ`, including zero for counts, with all neighbor formulas guarded by `n≥1`.
- **Odd-part alternative:** Euler's theorem at line 134 identifies `q(n)` with partitions into odd parts, **with repetitions allowed**. These are not the identical partition sets; the source asserts equality of their counts. Do not accidentally require both oddness and distinctness.
- **`k`-regular partitions `p_k(n)`** (§6, lines 1174–1177): partitions with **no part divisible by `k`**, not partitions with each multiplicity less than `k`. The source gives
  
  `Σ_{n≥0} p_k(n) z^n = ∏_{j≥1}(1-z^(k*j))/(1-z^j)`.
  
  The stated specialization `p_2(n)=q(n)` is an equality of counts using Euler, not identical allowed-part sets. The explicitly conjectured cases have `k∈{3,4,5}`. The general prose does not spell out the domain of `k`; **integer `k≥2` is the conventional intended reading**, to be declared if formalizing a clarified version. Do not silently quantify over `k=0` or the degenerate `k=1`.
- **`spt(n)`** (§6, line 1190): named but **not defined internally**; the reader is referred to Andrews or Chen. No second primary text has been retrieved to fill that gap. Its definition, zero case, and exact Chen inequalities remain formalization blockers for that historical item.

**Source example defect:** the printed “eight partitions of 9” at lines 132–133 includes `(5,3)` and `(5,2,1)`, both of which sum to **8**, not 9. The definition and generating function, not that faulty list, fix `q`. Replacing those two tuples by `(5,4)` and `(5,3,1)` is an editorial correction, not the source's printed enumeration. No conjecture is inferred from this example error.

### 2.2 Pointwise log-concavity and higher/order-`d` Turán

For a real sequence `a : ℕ → ℝ`, §1 defines (lines 108–115):

`LC_a(n) : a(n)^2 ≥ a(n-1)*a(n+1)`, for `n≥1`; label **`log-con`**.

`HT_a(n) : 4*(a(n)^2-a(n-1)*a(n+1))*(a(n+1)^2-a(n)*a(n+2)) ≥ (a(n)*a(n+1)-a(n-1)*a(n+2))^2`, for `n≥1`; label **`hig-Turan`**.

These are **weak** inequalities. “For `n≥T`” means `∀ n∈ℕ, T≤n → ...`, not just one value or infinitely many values. This paper's initial definition is pointwise/global over `n≥1`, unlike an unrelated source that may use “log-concave” as an eventual adjective. For cutoff claims the explicit tail restriction controls.

Jensen polynomials (§1, lines 117–124):

`J_a^(d,s)(X) = Σ_{i=0}^d binom(d,i)*a(s+i)*X^i`.

The source defines **order `d` at `n`** by hyperbolicity of **`J_a^(d,n-1)`**, i.e. all roots are real. Preserve the shift `n-1`, the binomial coefficients, and `d`'s natural/integer domain. It is not the same formula as `J_a^(d,n)`. At `d=2` this is the displayed quadratic; at `d=3` it is the cubic in lines 200–204. The phrase “higher order Turán inequalities” in `cp-1` and §6 refers to the **specific cubic inequality `hig-Turan`**, not simultaneous hyperbolicity for every degree. The historical order-`d` conjecture explicitly quantifies over `d≥4` instead.

For positive distinct counts, the source introduces **`Q(n)=q(n-1)*q(n+1)/q(n)^2`** (`defi-Bn`, lines 180–188). This gives `LC_q(n) ↔ Q(n)≤1`. If `F(n)=4*(1-Q(n))*(1-Q(n+1))-(1-Q(n)*Q(n+1))^2`, then

`HT_q`'s left side minus right side `= q(n)^2*q(n+1)^2*F(n)`.

This is a reader-verified algebraic reformulation, valid with positive denominators; it explains the normalization in `eq-q-turan` (185–187). Strict `F>0` is stronger than the conjecture's weak inequality. A formalization can avoid division entirely by retaining `hig-Turan` over integer or real casts of the actual counts.

### 2.3 Quartic invariants: exact definitions and substitution

§6, lines **1183–1189**, defines the following polynomials in five real (or integer) coefficients:

```text
A(a0,a1,a2,a3,a4) = a0*a4 - 4*a1*a3 + 3*a2^2
B(a0,a1,a2,a3,a4) = -a0*a2*a4 + a2^3 + a0*a3^2 + a1^2*a4 - 2*a1*a2*a3
I(a0,a1,a2,a3,a4) = A(a0,a1,a2,a3,a4)^3 - 27*B(a0,a1,a2,a3,a4)^2
```

There are no local equation labels on these displays. Their durable anchor is §6, paragraph beginning **“Last but not least”**, followed by **“three invariants of the quartic binary form.”** No additional binomial rescaling of the arguments is printed or permitted in a literal transcription.

For a sequence `a`, define editorial abbreviations `A_a(n)`, `B_a(n)`, `I_a(n)` by inserting exactly

`(a(n-1), a(n), a(n+1), a(n+2), a(n+3))`.

Thus, for example,

```text
A_q(n) = q(n-1)*q(n+3) - 4*q(n)*q(n+2) + 3*q(n+1)^2
B_q(n) = -q(n-1)*q(n+1)*q(n+3) + q(n+1)^3
         + q(n-1)*q(n+2)^2 + q(n)^2*q(n+3)
         - 2*q(n)*q(n+1)*q(n+2)
I_q(n) = A_q(n)^3 - 27*B_q(n)^2
```

**Signed arithmetic is essential:** cast natural counts to `ℤ` or `ℝ` **before** multiplication/subtraction in these formulas (or define polynomials over that ring). Natural-number truncated subtraction does not preserve either polynomial. These integral-polynomial positivity statements agree over `ℤ` and `ℝ` after justified casts; no analytic `I_1` or square roots are needed in their statement.

**Notation collision:** §4 `A(n)` (`defi-An`, lines 827–847) is instead the analytic ratio `M(n-1)M(n+1)/M(n)^2`. §6 `A` is the five-variable polynomial above. Similarly §1–§4 `I_1(s)` is the modified Bessel function, not the quartic invariant `I`. The final conjecture depends on **§6's polynomials**, not these earlier analytic objects.

## 3. Current-source conjecture and research prompt

### DJ-C1 — Three strict invariant inequalities for distinct partitions

- **Anchor:** §6, **lines 1193–1200**, final `con` environment, beginning **“Let `a_n=q(n)`, then”**; the three clauses are respectively at **1196, 1197, 1198**. It has **no TeX label**. The shared theorem counter declared at lines 45–50 makes this Conjecture **6.1** in the source's numbering scheme; this number is inferred from the TeX counters, not independently checked against a compiled PDF.
- **Attribution:** presented by Dong–Ji as “corresponding conjectures on `q(n)`,” motivated by Chen's invariant inequalities, not attributed to Chen or Craig–Pun as a conjecture about `q`.
- **Status in v1:** explicitly conjectured, no proof or answer supplied in this source. No subsequent-literature status is claimed.
- **Full quantifier map:** for the actual distinct-part count `q`, the single compound assertion is

```text
(∀ n∈ℕ, n≥230 → A_q(n)>0) ∧
(∀ n∈ℕ, n≥272 → B_q(n)>0) ∧
(∀ n∈ℕ, n≥267 → I_q(n)>0).
```

There are no extra free sequences or parameters, no exceptions to the indicated tails, and no existentially chosen thresholds. The smallest window in the first clause is `q(229),…,q(233)`, not `q(230),…,q(234)`.

**Do not weaken or strengthen:** all three clauses are strict, with distinct inclusive thresholds. Asserting all three only for `n≥272` loses the `A` range 230–271 and the `I` range 267–271. Asserting them all for `n≥230` adds unprinted claims. The source **does not say these thresholds are minimal**: failure at 229, 271, or 266 is not part of this conjecture. No leastness clause or classification of earlier indices should be manufactured.

**Formalization blockers/obligations:** actual finite partition count and finiteness; no-repeat predicate; zero and positive counts if normalized formulas are used; signed polynomial interpretation; exact five-term index window; separate tail hypotheses. These are precise and appear suitable for a future theorem statement once definitions are implemented, but this inventory implements none and proves none. There is no source ambiguity requiring a weakened arbitrary-sequence substitute.

### DJ-P1 — Unified determination of `k`-regular cutoff functions

- **Anchor:** §6, **line 1181**, paragraph following the two Craig–Pun displays (1177–1180), especially **“It would be interesting to find a unified way to determine such `N_k` and `M_k` in terms of `k`.”** No local label.
- **Status:** explicit research direction, not an asserted theorem and not a new table of guessed numbers.
- **Dependencies:** `p_k` from 1174–1177 and the **minimal** cutoffs defined in the preceding historical discussion (DJ-H4 below). In context these are respectively the least eventual LC and cubic-HT thresholds, with the **inclusive** convention `n≥N_k`, `n≥M_k`.
- **Quantifier shape of the task, not a source theorem:** seek a method/formula assigning the appropriate cutoffs as functions of the integer parameter `k` across the intended `k`-regular family (conventionally `k≥2`). The prompt does not specify what counts as “unified,” prescribe an exact formula, or state a uniform bound independent of `k`. In particular `∀k ∃N_k,M_k` and `∃N,M ∀k` are different, and the latter is not asked or asserted.
- **Preserved modality:** the immediately preceding wording is **“we could show that their conjectured values are true. Here we omit the details”**, followed by **“our method can not be applied to find the values `N_k` and `M_k` for any fixed `k`”** and then the unified-method prompt. Record this as the authors' stated limitation of their method and a prospective request. Do not convert it to impossibility of determining any cutoff or a claim that the listed small cases remain unverified by the authors. The wording “any fixed `k`” is awkward beside the claimed cases; the final sentence nevertheless clearly asks for an all-parameter determination.
- **Blockers:** specify the parameter domain, precise positive-index minimum, and what a successful determination means. An existential theorem that arbitrary functions exist would not answer the methodological request. No all-`k` numerical conjecture is printed; no guessed formula is attributed to this paper.

## 4. Historical conjectures and claims answered/reported in this source

These are inventoried because they are explicit conjectures in the source narrative. They must not be counted as new, currently open conjectures of Dong–Ji.

### DJ-H1 — Chen's cubic higher Turán conjecture for ordinary partitions

- **Anchor:** §1, **lines 127–128**, “Chen ... conjectured ... for `n≥95`.” No local label.
- **Statement:** `∀n∈ℕ, n≥95 → HT_p(n)` with exactly `hig-Turan` and the ordinary partition counts from line 126.
- **Attribution/status:** Chen (`Chen-2017`); reported **proved by Chen, Jia, and Wang** (`Chen-Jia-Wang-2019`). Bibliography at 1222–1224 identifies the cited works.
- **No added leastness:** the printed historical statement gives a valid tail from 95, not an explicit minimum assertion.
- **Blocker:** source proof is external and has not been transcribed/checked here. A theorem statement can use the signed `HT` polynomial, but a “proved” inventory status is a report of the source, not a new Lean proof.

### DJ-H2 — Chen–Jia–Wang's eventual order-`d` conjecture for ordinary partitions

- **Anchor:** §1, **lines 128–129**, “for `d≥4`, there exists a positive integer `N_p(d)`.” No local label.
- **Statement:** `∀d∈ℕ, d≥4 → ∃N∈ℕ, N>0 ∧ ∀n∈ℕ, n≥N → Hyperbolic(J_p^(d,n-1))`.
- **Quantifier fidelity:** `N` may depend on `d`; neither an explicit value, least value, nor a cutoff uniform in every degree is conjectured here. “For sufficiently large `n`” has this degree-dependent eventual meaning, not infinitely many isolated `n`.
- **Attribution/status:** Chen, Jia, and Wang; reported **confirmed by Griffin, Ono, Rolen, and Zagier** (`Griffin-Ono-Rolen-Zagier-2019`, bibliography 1248). No new open question about general-degree existence is supplied by this passage.
- **Blockers:** actual `p`, polynomial construction, binomial coefficients, shifted index, definition of real-rootedness/hyperbolicity, and an external proof. No ambiguity about degree should be hidden by replacing order `d` with the single cubic inequality.

### DJ-H3 — Craig–Pun `cp-1`, confirmed by this paper

- **Anchor:** §1, **lines 141–146**, active `con` at **142–143**, explicit label **`cp-1`**, source-counter Conjecture **1.1**. Repeated in abstract 94–95 and organization 209; these are not separate claims.
- **Exact compound assertion:** `(∀n∈ℕ, n≥33 → LC_q(n)) ∧ (∀n∈ℕ, n≥121 → HT_q(n))`.
- **Attribution:** environment explicitly says **Craig–Pun** (`Craig-Pun-2021`, bibliography 1228).
- **Status in v1:** the authors explicitly say they **confirm** it at 145–146 and supply §5's proof, **1047–1171**, based on the analytic bounds of §§2–4. This is an answered historical conjecture, not a final open one.
- **Strength of the claimed proof:** lines 1061–1072 claim `Q(n)<1` for all `n≥33`; 1074–1078 claim strict `F(n)>0` for all `n≥121`. Finite ranges `33≤n≤1365` and `121≤n≤1365` are said to be checked; no code, output, or certificate is supplied. The tail uses `thm-B` and Jia's lemma (1052–1057). This inventory has read those arguments but has not independently certified the finite checks or formalized the analytic proof.
- **Related consequence, not another conjecture:** Theorem `coro-tulan-equiv`, lines 200–204, asserts all zeros of `q(n-1)+3q(n)x+3q(n+1)x²+q(n+2)x³` are real for `n≥121`.
- **No added minimality:** neither clause of `cp-1` explicitly says that 33 or 121 is the least threshold. Do not import DJ-H4's “minimal” wording into `cp-1`.
- **Blockers:** actual distinct count and positivity, normalized-inequality equivalence if used, Bessel/integral/asymptotic infrastructure for reproducing the proof, and certified finite checks. The source status remains “proved here” even though no Lean proof is delivered by this inventory.

### DJ-H4 — Craig–Pun's minimal `k`-regular cutoffs for `k=3,4,5`

- **Anchor:** §6, **lines 1177–1181**, prose “the minimal number `N_k` and `M_k`,” displays **1178, 1180**, and the claim of omitted verification **1181**. No local label.
- **Full displayed data:**

| `k` | minimum LC cutoff `N_k` (`n≥N_k`) | minimum cubic-HT cutoff `M_k` (`n≥M_k`) |
|---:|---:|---:|
| 3 | 58 | 185 |
| 4 | 17 | 64 |
| 5 | 42 | 137 |

- **Full quantifier map:** for each listed row and the **actual** no-part-divisible-by-`k` count `p_k`, `N_k` is the least admissible positive integer `N` for which `∀n≥N, LC_(p_k)(n)`, and `M_k` is the least admissible positive integer `M` for which `∀n≥M, HT_(p_k)(n)`. The source does not separately specify the cutoff index domain, so “positive” here is an explicit reader convention ensuring the neighbor formulas are meaningful at every checked center. All six printed values are positive and exceed 1.
- **Minimality obligation:** one must retain both universal tails and leastness, not merely sufficient cutoffs. With positive-index minima and any listed `T>1`, tail validity together with failure at **`T-1`** would suffice for leastness: that failing center belongs to every smaller positive cutoff's required tail. This is an editorial verification criterion, not an exhibited source computation. The paper supplies no failure witnesses at 57/16/41 or 184/63/136.
- **Attribution/status:** historical Craig–Pun conjectures. Dong–Ji say they **“could show”** the conjectured values are true by a similar argument, **omitting details**. Preserve this intermediate provenance: **claimed verification, details omitted**, not a proof reproduced in this paper, and not an unqualified declaration that these are still open. The omitted details also prevent independently checking whether the authors verified leastness as well as sufficiency.
- **Blockers:** specify cutoff domain, implement the actual family, retain weak LC/HT and inclusive inequalities, prove both tail and minimum obligations. No original Craig–Pun primary has been retrieved in this assignment to fill the omitted proof.

### DJ-H5a / DJ-H5b — Chen's quartic-invariant conjectures for `p` and `spt`

- **Anchor:** §6, **lines 1183–1191**, especially **1190**: “Chen ... conjectured both the partition function `p(n)` and the spt-function `spt(n)` satisfy the inequalities derived from the invariants of the quartic binary form for large `n`.” The preceding display 1185–1189 gives `A,B,I`; the two named sequences are split here solely to preserve different reported statuses.
- **What is and is not specified:** this is an explicit historical conjecture mention concerning **both** sequences and **eventual** invariant-derived inequalities. It does not reproduce the complete original list of Chen inequalities or their exact hypotheses. The nearby definitions and final `q` conjecture suggest positivity questions involving `A,B,I`, but **that suggested reconstruction is not an exact statement of Chen's full conjecture**. In particular, do not silently assign the final `q` thresholds to either sequence or assert an unstated exact `I` inequality from the bibliographic title.
- **DJ-H5a (`p`) status:** line 1190 broadly reports Chen's conjectured inequalities on `p` **proved** by Banerjee and Jia–Wang. It then states two precise instances:
  
  `∀n∈ℕ, n≥221 → B_p(n)>0` (independent work of Banerjee and Jia–Wang);
  
  `∀n∈ℕ, n≥185 → A_p(n)>0` (Banerjee; the formula continues on line 1191).
  
  These two **strict**, **inclusive** tail bounds are printed as results, not minima. The paragraph gives no explicit `I_p` formula/threshold theorem. Preserve the broad reported resolution and the narrower explicit examples together: absence of an `I` display is **not evidence that the paper calls an `I_p` case open**.
- **DJ-H5b (`spt`) status:** mentioned as Chen's historical conjecture; this passage supplies **no resolution** for that sequence. That is source-local nonresolution, not a claim that it remains open in the present literature. Its internal definition and exact full inequalities are unavailable here.
- **Quantifier map:** “for large `n`” is eventual, with a threshold allowed to depend on the sequence/inequality; the complete inequality family is not reproduced, so an exact universal conjunction cannot faithfully be manufactured. For the two explicit `p` results the quantified formulas above are exact. These clauses are not merely tests at 185 or 221.
- **Attribution locators:** `Chen-2017` at bibliography 1222; `Banerjee-2022-1` at 1216 (listed as “submitted,” no locator provided there); `Jia-Wang-2020` at 1263; `Andrews-2008` at 1214. These locators identify citations only; no second primary was retrieved/inventoried.
- **Blockers:** recover the original full conjecture before a theorem-type transcription, define `spt` and its domain, preserve signed polynomials and the five-entry shift, and distinguish reported external proofs from formal proofs in this repository.

## 5. Related statements that are not extra open items

1. **Ordinary LC at `n≥26`**, §1 lines 126–127, is cited as a theorem of DeSalvo–Pak and Nicolas. This source does **not** explicitly call that particular statement a conjecture; do not add a separate Chen-LC historical conjecture merely because another paper does.
2. **Craig–Pun's eventual order-`d` result for `q`**, line 141, is background reported as established, not a new open general-degree problem.
3. **Analytic bound statements** at 150–197 and all claims inside §§2–4 are presented as theorems/lemmas or steps in their proofs. “We claim,” “it suffices,” and “we shall show” inside those proofs are local obligations the authors purport to discharge, not unanswered research questions.
4. The prospective “problems for further investigation” in the organization paragraph (209) points to §6's actual research prompt and final conjecture; it is not another unspecified problem to count.
5. Bibliography titles at 1216 and 1220 refer to Chen's conjectures and Chern–Fu–Tang/Heim–Neuhauser conjectures. The titles alone supply neither another statement nor enough hypotheses to invent one. The bibliography was read in full, not mined as an extra primary inventory.

## 6. Fidelity risks and formalization handoff

### Statement-level safeguards

- Use **actual finite unordered counts**, not a general positive sequence satisfying a convenient recurrence. Distinct, odd, and `k`-regular objects must not be conflated even where their counts agree.
- Keep `n≥1` around neighbor formulas; Lean natural subtraction at zero would otherwise silently change the intended indexing. All explicitly printed conjectural cutoffs already imply that guard.
- Evaluate the invariant polynomials over signed arithmetic. Keep `I=A³-27B²`, the negative `B` leading monomial, all multiplicities, and the argument order. Do not replace `I>0` by only `A>0` and `B>0`.
- The final three tails have **no claimed minimality**. The historical six `k`-regular cutoffs **do** have claimed minimality. Both use `n≥T`, not Roy's unrelated `n>T` convention in the old inventory.
- Historical DJ-H2 has `∀d ∃N(d) ∀n`; the unified-`k` prompt is methodological; neither authorizes a single threshold uniform in all degrees or all bases.
- “Resolved” in this document always has a named source attribution. `cp-1` has a supplied paper proof; DJ-H4 has a claim with details omitted; DJ-H1/H2/H5a cite external proofs; DJ-H5b has no stated resolution. None of these labels claims a Lean proof or a current literature survey.

### Proof-reproduction risks, not additional conjectures

Reading the entire proofs reveals details a later verifier must not blindly copy. This inventory does not adjudicate the full analytic argument.

- **Nonunique equation labels:** `defi-I-e` is used for `E_Q` at 190–192 and for `E_I` at 243–246; `bound-R` occurs at 164–166 and 705–707. Cite section/line context as well as labels. The §2 reference to “Theorem `defi-x`” at 217 points to a notation equation rather than a theorem.
- **Neighbor-domain checks:** 359 applies the Bessel estimate at a central `ν(n)≥26` to neighbors, and 832 similarly invokes count bounds at a central `ν(n)≥43`. The displayed lemmas require their own argument thresholds; a proof assistant needs explicit neighbor bounds or a stronger central threshold. The final lemmas' larger working ranges may address the intended applications, but these intermediate statements should not be imported without checks.
- **Threshold typo:** 757 announces a sufficient goal at `ν(n)≥38`, while the subsequent proof and theorem use `ν(n)≥43` (787–808 and 173–175). Preserve the actual theorem threshold, not that isolated stronger-looking goal.
- **Exact versus rounded threshold:** 1123 says “`ν(n)=67` whenever `n=1365`,” whereas `ν(n)=π√(24n+1)/(6√2)` (`defi-x`, 151–153) is not an integer-rounded definition. The intended cutoff relation used elsewhere is `ν(n)≥67` iff integer `n≥1365`. A formal proof needs inequalities, not the printed exact equality.
- **Finite checks:** §5's finite checks at 1072 and 1078 are assertions without accompanying data/code. Reading them is not executing them. A downstream reproduction requires an exact verified count algorithm and check range, as well as the rigorous infinite tail.
- **spt and external statements:** no exact Chen invariant family or internal `spt` definition can be recovered solely by plausible analogy. This blocks a complete historical theorem type, not DJ-C1's precisely printed `q` formulas.

## 7. Suggested machine-readable claim records (not manifest edits)

The following JSON uses **exactly the eight existing manifest claim fields**: `id`, `location`, `kind`, `statement`, `status`, `lean_file`, `lean_declaration`, `notes`. Suggested parent paper ID is **`arXiv:2303.05243v1`**. It is not an inserted manifest entry. Every `status` is `blocked` because this assignment produces source documentation only and supplies no Lean theorem; the separate source-local mathematical statuses are explicitly retained in `notes`. This does **not** reclassify a reported resolved conjecture as mathematically open, nor a precise final statement as semantically ambiguous. The single final conjecture retains all three clauses in one record; the historical `p`/`spt` pair is split because their reported resolutions differ.

```json
[
  {
    "id": "DJ-C1-q-quartic-invariants",
    "location": "arXiv:2303.05243v1 paper.tex section 6, lines 1193-1200; unlabeled final con (source-counter Conjecture 6.1); definitions lines 1183-1189",
    "kind": "conjecture",
    "statement": "For the actual distinct-part partition count q(n), A(q(n-1),q(n),q(n+1),q(n+2),q(n+3))>0 for every integer n>=230, B on the same window is >0 for every n>=272, and I on the same window is >0 for every n>=267, where A=a0*a4-4*a1*a3+3*a2^2, B=-a0*a2*a4+a2^3+a0*a3^2+a1^2*a4-2*a1*a2*a3, and I=A^3-27*B^2.",
    "status": "blocked",
    "lean_file": null,
    "lean_declaration": null,
    "notes": "Explicit final conjecture of Dong-Ji, unresolved in inspected v1; no present-literature status claimed. All three strict inclusive tails retained; source does not assert minimality. Cast actual natural counts into a signed ring before polynomial subtraction. This inventory supplies no implementation/proof; full definition and quantifier map in DongJiInventory.md. Source 1294 lines, 72493 bytes, SHA256 d235195335f1ba8d7677d8a2e5415c354f1cbf70eb6768433ba9d085d7b31a64."
  },
  {
    "id": "DJ-P1-unified-kregular-cutoffs",
    "location": "arXiv:2303.05243v1 paper.tex section 6, line 1181, unified-way sentence; family/cutoffs lines 1174-1180",
    "kind": "problem",
    "statement": "Find a unified way to determine in terms of k the minimal eventual log-concavity cutoff N_k and cubic higher-Turan cutoff M_k for p_k(n), the number of partitions of n with no part divisible by k, using inclusive tails n>=N_k and n>=M_k.",
    "status": "blocked",
    "lean_file": null,
    "lean_declaration": null,
    "notes": "Explicit prospective research prompt, not a numerical all-k conjecture or a uniform k-independent bound. General parameter domain not explicit (conventionally integer k>=2); unified method is not specified as a formal output. Preserve preceding omitted-verification claim and method-limitation wording. Do not replace by a vacuous existential choice of functions."
  },
  {
    "id": "DJ-H1-Chen-p-cubic",
    "location": "arXiv:2303.05243v1 paper.tex section 1, lines 127-128; hig-Turan lines 112-115",
    "kind": "conjecture",
    "statement": "Chen's historical conjecture that the ordinary partition count p(n) satisfies the displayed cubic higher-Turan inequality for every integer n>=95.",
    "status": "blocked",
    "lean_file": null,
    "lean_declaration": null,
    "notes": "Source explicitly reports proof by Chen-Jia-Wang; historical/resolved, not new open material. Weak polynomial inequality, inclusive threshold, no printed leastness. External proof not retrieved/transcribed here; blocked records absence of a supplied Lean result, not mathematical nonresolution."
  },
  {
    "id": "DJ-H2-ChenJiaWang-p-order-d",
    "location": "arXiv:2303.05243v1 paper.tex section 1, lines 128-129; Jensen definition lines 117-124",
    "kind": "conjecture",
    "statement": "For every integer d>=4 there exists a positive integer N_p(d) such that for every integer n>=N_p(d), the Jensen polynomial J_p^(d,n-1)(X)=sum_(i=0)^d binom(d,i)*p(n-1+i)*X^i has only real roots.",
    "status": "blocked",
    "lean_file": null,
    "lean_declaration": null,
    "notes": "Attributed to Chen-Jia-Wang and reported confirmed by Griffin-Ono-Rolen-Zagier. Historical/resolved in source. Quantifier order is forall d, exists positive N depending on d, forall n in tail; neither explicit nor least nor degree-uniform cutoff. No polynomial implementation or external proof transcribed."
  },
  {
    "id": "DJ-H3-CraigPun-cp1",
    "location": "arXiv:2303.05243v1 paper.tex section 1, lines 141-146, label cp-1; section 5 proof lines 1047-1171",
    "kind": "conjecture",
    "statement": "Craig-Pun's compound conjecture that distinct-part partition counts q(n) are log-concave for every integer n>=33 and satisfy the displayed cubic higher-Turan inequality for every integer n>=121.",
    "status": "blocked",
    "lean_file": null,
    "lean_declaration": null,
    "notes": "Explicit historical con confirmed by Dong-Ji with supplied analytic proof; not a current open conjecture of this source. Weak original inequalities; proof claims strict normalized inequalities. No minimum assertion in cp-1. Finite verification ranges 33..1365 and 121..1365 asserted without data; not independently executed here. No Lean proof in this documentation-only assignment."
  },
  {
    "id": "DJ-H4-CraigPun-kregular-minima",
    "location": "arXiv:2303.05243v1 paper.tex section 6, lines 1177-1181; N display 1178, M display 1180",
    "kind": "conjecture",
    "statement": "For k=3,4,5 respectively the minimal cutoffs for log-concavity of the actual k-regular partition count p_k(n), valid for every n>=N_k, are N_k=58,17,42; the minimal cutoffs for its cubic higher-Turan inequality, valid for every n>=M_k, are M_k=185,64,137.",
    "status": "blocked",
    "lean_file": null,
    "lean_declaration": null,
    "notes": "Historical Craig-Pun conjectures; Dong-Ji say they could show these values true by similar arguments and omit details. Record claimed verification/details omitted, not a supplied proof or an unqualified still-open status. Preserve all six minima, not merely sufficient bounds. Positive-index cutoff convention must be explicit; source gives no predecessor-failure certificates."
  },
  {
    "id": "DJ-H5a-Chen-p-invariants",
    "location": "arXiv:2303.05243v1 paper.tex section 6, lines 1183-1191, especially 1190-1191",
    "kind": "conjecture",
    "statement": "Chen's historical conjecture that ordinary partition counts p(n) satisfy the inequalities derived from quartic-binary-form invariants for sufficiently large n; this source reports them proved and explicitly states B(p(n-1),p(n),p(n+1),p(n+2),p(n+3))>0 for every n>=221 and A on the same window >0 for every n>=185.",
    "status": "blocked",
    "lean_file": null,
    "lean_declaration": null,
    "notes": "Full original inequality family not reproduced, so no exact I_p clause/threshold reconstructed. Broad resolution attributed to Banerjee and Jia-Wang; explicit B result to both independently, A to Banerjee. Strict inclusive bounds, no minimality asserted. Absence of an explicit I display does not establish an open I_p case. Exact historical theorem type/external proof requires original source outside this inventory's scope."
  },
  {
    "id": "DJ-H5b-Chen-spt-invariants",
    "location": "arXiv:2303.05243v1 paper.tex section 6, line 1190; context/invariants lines 1183-1189",
    "kind": "conjecture",
    "statement": "Chen's historical conjecture that the spt-function satisfies inequalities derived from quartic-binary-form invariants for sufficiently large n.",
    "status": "blocked",
    "lean_file": null,
    "lean_declaration": null,
    "notes": "Mentioned alongside p but no resolution for spt stated in this source. Current literature status not checked. spt definition referred externally to Andrews/Chen and exact original inequality family not reproduced; do not infer a complete A/B/I positivity theorem or thresholds from analogy. Quantification is eventual but precise thresholds/dependencies and full clauses cannot be reconstructed here."
  }
]
```

## 8. Coverage conclusion

The newly selected arXiv v1 is fully read, including every proof, comment, concluding paragraph and bibliography entry. The active source has **two conjecture environments**: historical **`cp-1`** (two clauses, proved here) and the final **unlabeled `q` invariant conjecture** (three strict tails, unresolved here). The concluding **unified `k`-regular cutoff prompt** and **all historical conjecture mentions** are separately retained above, including six claimed minimal cutoffs and the incompletely restated Chen `p`/`spt` family. The eight suggested records are documentation-only; they are not eight newly open discoveries. No second primary was retrieved, no manifest was edited, no old claim was overwritten, and no Lean or experimental theorem is asserted.


## 9. Parent integration outcome

The source-reader narrative above records the scope of that bounded assignment,
not a frozen description of the later integrated batch. In round 2's cumulative
`manifest.json`, DJ-C1 is represented by three `formalized_sorry` clause records
(DJ-C1A/B/I), one per actual Lean declaration, retaining all three exact tails.
The other seven suggested groups retain their separate source-local statuses
and blockers. This gives ten new claim records, **not ten new open findings**.
`DongJiClaims.lean` implements actual cardinalities and signed invariants;
`Round2Review.md` records the independent fidelity pass and actual checks.
The original seven nonmanifest round-1 artifacts and thirteen old claim records
are unchanged; only the cumulative manifest is advanced. Universal positivity
proofs remain admitted.
