# Round 3 source inventory: blocked CHVT retrieval and one primary IGC fallback

## Decisive disposition

1. **Carlini–Hà–Van Tuyl (CHVT), *Computing the spreading and covering numbers*, DOI `10.1081/AGB-100107953`, was not obtained as primary full text.** The DOI request returned a corporate home page, the publisher PDF returned HTTP 403, and the inspected author publication list links only to the publisher. **Excluded for retrieval failure, not for absence of conjectures.** No assertion about that paper's mathematical contents is inferred from its abstract, citations, or metadata.
2. The one authorized neighboring paper was successfully obtained: **A. Geramita, D. Gregory, L. Roberts (GGR), *Monomial ideals and points in projective space*, Rendiconti del Seminario Matematico, Università e Politecnico di Torino 42(2) (1984), 1–10.** It is a primary announcement by the authors, explicitly an expanded lecture **without proofs**, not the later 1986 30-page paper of the same title. All ten pages, including footnote and bibliography, were read in order through the PDF's text layer and independent OCR. Mathematical OCR limitations are isolated below; they do not obscure the principal rank conjectures.
3. GGR explicitly recalls **two precise historical conjectural families**: Ideal Generation and Cohen–Macaulay Type, each with a one-dimensional point-ideal formulation and a zero-dimensional Artinian counterpart. Both are inventoried, even though IGC was the preferred fallback. The primary statement is **generic maximal rank**, not an assertion about every configuration in generic s-position and not about every Artinian ideal with the specified Hilbert function.
4. At most **one assertion-containing paper** is selected here: GGR 1984. No second fallback was followed, no descendant was dispatched, and no Lean or manifest was edited. Present-day open/resolved status and repository deduplication are **not** established by this reading. They remain the parent's audit responsibilities. A source-stated 1984 conjecture must not automatically be advertised as open today.

## Frontier read and provenance

I read `Round2SourceInventory.md` and `Round2Novelty.md` before retrieval. The former reports that Babcock–Van Tuyl names IGC without stating it and that its explicit-bijection question is ambiguous; the latter does not supply an IGC statement. I also inspected the bibliography of its retained primary TeX, arXiv:1109.5847v2, which cites GGR's **1986** paper, *J. Pure Appl. Algebra* 40, 33–62. The fallback is an earlier primary announcement of results with the same authors/title, not an unverified claim that the two versions are textually identical.

### Retrieval ledger

All retained downloads are under `/tmp`; none is a durable repository copy. Tool fetches were made in this round. The environment's generated filenames contain runtime timestamps; no externally certified retrieval date is asserted from those filenames.

| Resource | Outcome and retained evidence |
|---|---|
| <https://doi.org/10.1081/AGB-100107953> | HTTP 200, 151,888-byte HTML; the document is the Taylor & Francis **corporate homepage**, titled “Taylor & Francis – Fostering human progress through knowledge,” not the article. Local `fetch-1792906729422-ea73dff.html`; SHA-256 `1636ef0b339edc841ba22ceb75dec872a94c97c0bb926d473c7f6cf48ac9f1b6`. |
| <https://www.tandfonline.com/doi/pdf/10.1081/AGB-100107953> | HTTP 403; no PDF retained. Not retried. |
| <https://ms.mcmaster.ca/~vantuyl/papers.html> | HTTP 200, 43,807 bytes; author publication list, lines 964–969 links CHVT only to `http://www.tandfonline.com/doi/abs/10.1081/AGB-100107953`, identifies *Communications in Algebra* 29 (2001), 5687–5699. Local `fetch-1792906745182-5f03139.html`; SHA-256 `c80ebb7262a04b71f331593b9dc3a8016b4ad00c12d2011c036b29d513345aab`. The list also names the authors' tutorial on IGC but supplies no link there. |
| `https://vantuyl.math.mcmaster.ca/research.html` | DNS failure; this guessed author-host spelling was not a source. |
| <https://math.tulane.edu/~tai/myresearch.html> | HTTP 403; no primary text retained. |
| Parent-supplied raw author PDF `http://129.81.170.14/~tai/papers/sprdcvr4.pdf` | Fetch ended with `context deadline exceeded`; no primary text retained. This known alternate locator was tried after parent steering, not repeatedly queried. |
| Current author-mirror PDF `https://math.tulane.edu/~tai/papers/sprdcvr4.pdf` | HTTP 403; no primary text retained. |
| CiteSeerX document `10.1.1.607.9600` | Requested `https://citeseerx.ist.psu.edu/document?repid=rep1&type=pdf&doi=10.1.1.607.9600`; HTTP 404, no primary text retained. |
| Web discovery | Exact title/author searches found the publisher, author publication lists, and already-known graph papers. Exact-title `filetype:pdf` returned no result. These are discovery outcomes, not evidence of CHVT's contents. |
| **GGR 1984 canonical journal-hosted PDF** | <https://seminariomatematico.polito.it/rendiconti/cartaceo/42-2/Volume%2042-2%20(1984)%20-%2001%20-%20Monomial%20ideals%20and%20points%20in%20projective%20space.pdf>, HTTP 200, 509,295 bytes, ten pages, no encryption. Local `fetch-1792906771676-67789e5.pdf`; SHA-256 `f4a6266dec99fd9df1c9563393c76e9d819672cbe3ad22e083dd121ccd0b5732`. |

The fetch files above have common directory `/tmp/yah/dl/01a17150-ed55-71aa-ab8a-e84987b5d2e7/`. Derived layout text: `/tmp/graphs-r3-ggr1984.txt`, 416 lines, SHA-256 `83e0cb82a4b408375ba597ba3dc8ae82d250b6d1755a6209695ecf74c92f3445`; raw extraction `/tmp/graphs-r3-ggr1984-raw.txt`; independent Tesseract OCR and 300dpi page images `/tmp/graphs-r3-ggr-ocr/page-01.*` through `page-10.*`. OCR is an aid, not a substitute source/version. PDF producer metadata records ABBYY digitization on 28 May 2008; that is **not** the paper's publication date.

The parent independently supplied the indexed DOI of the later 1986 paper, `10.1016/0022-4049(86)90029-0`. That DOI identifies the **later** paper, not this 1984 announcement; it is recorded as an edge/provenance handoff, not used as evidence for this announcement's detailed mathematics.

### Version and coverage limits

The printed header is volume 42, issue 2 (1984). The summary says this expands Geramita's May 1983 lecture, full proofs to appear elsewhere. The p1 footnote identifies the lecture as 5 May 1983; p10 records receipt on 12 October 1983. Printed page numbers 1–10 are identical to PDF page indices and are the durable locators below.

**Reading coverage:** p1 title/summary, all §1 on pp1–5, all §2 on pp6–8 including Theorem 2.7 and Remark 2.8 table/exceptions, all §3 on pp8–10, all six bibliography entries and concluding address/receipt line. There is no appendix or additional conclusion. Both full extracted text and independent pagewise OCR were read. This is full **page/prose coverage**, not a claim that damaged OCR has certified every mathematical glyph. Brackets in some §3 floor/ceiling formulas and a degree typo in Remark 2.5 are flagged; no new formalization target rests on them. I did not read the cited original GO/R papers or the later GGR 1986 full-proof paper. Coverage is one selected paper, not the literature.

## Definition map and ambient hypotheses

### Point ideals and genericity (§1, pp1–2)

- Start with a field `k`, integers `n,s` with `s > n`, and **distinct k-rational points** `P₁,…,P_s` of projective n-space. Set `R = k[X₀,…,X_n]`; `I` is their homogeneous vanishing ideal (intersection of the associated height-n point primes), `A = R/I`.
- The Hilbert function is `H(A,t) = dim_k A_t`. The source's **generic s-position** means exactly
  `H(A,t) = min(binomial(t+n,n), s)` for every integer `t ≥ 0`.
  This is a condition on the Hilbert function, **not** the stronger assertion that every rank of every multiplication map is generic.
- The source identifies the generic-s-position configurations with a nonempty open locus `V_{n,s}` in `(P^n)^s`. It says for infinite `k`, almost every set is in generic s-position, attributing that fact to `[G-O,I]`. Ranks in the first/last terms of a minimal resolution need not be constant on `V_{n,s}`; each is constant on a nonempty open subset. This distinction is essential to the conjectures' quantifiers.
- `d` is the **least** nonnegative integer with `dim A_d=s`, equivalently the least `d` with `binomial(d+n,n) ≥ s`. Thus `binomial(d+n−1,n) < s ≤ binomial(d+n,n)`.
- The special equality case `s=binomial(d+n,n)` is explicitly separated and reported already resolved. The rest of §1 assumes the **strict case** `s < binomial(d+n,n)`; then `I_t=0` for `t<d` and `I_d ≠ 0`.
- `ν(I)` (the scan/OCR sometimes looks like `v` or `p`) is the minimal number of homogeneous ideal generators, equivalently the rank of `F₁` in a minimal graded free resolution of `A`. `r(A)` is Cohen–Macaulay type, equivalently rank of `F_n`. These are different invariants.

### Hyperplane reduction and the Artinian Hilbert function (§1, pp3–5)

For infinite `k` the source chooses coordinates so that `X₀` is a non-zero-divisor on `A`. Set `S=k[X₁,…,X_n]`, `J=(I+(X₀))/(X₀)`, and `B=S/J ≅ A/X₀A`. This quotient notation does **not** mean dividing each element of `I` by `X₀`.

Put

- `h := s − binomial(d+n−1,n) > 0`,
- `m := binomial(d+n,n) − s = dim I_d = dim J_d > 0` in the strict case.

Equation (1.3), p3, gives

```
dim B_t = binomial(t+n−1,n−1)   for 0 ≤ t < d,
dim B_d = h,
dim B_t = 0                    for t > d.
```

Equivalently `J_t=0` for `t<d`, `J_t=S_t` for `t>d`, and `J_d` is an `m`-dimensional subspace of `S_d`. The paper reports `ν(I)=ν(J)` and `r(A)=r(B)` for this regular hyperplane reduction.

For the type conjecture, `M=⊕_{t>0} B_t` is the homogeneous maximal ideal; `Soc(B)=ann_B(M)` and `r(B)=dim_k Soc(B)`. The source identifies possible socle degrees as `d−1,d`. Multiplication induces

`φ : B_{d−1} → Hom_k(B₁,B_d)`, with `φ(b)(u)=ub`.

Its kernel is the degree-`d−1` socle, and all of `B_d` is socle. In the nontrivial `n≥2, s>n` setting here, `d≥2`, so `dim B₁=n` and `dim B_{d−1}=binomial(d+n−2,n−1)`. Do not replace `φ` by an arbitrary linear map: it is the multiplication map of this quotient algebra.

### Lifting (Definition 1.7, p5)

A homogeneous ideal `J ⊆ S` **lifts** to an ideal `I ⊆ R` if (i) `I` is radical, (ii) `X₀` is a non-zero-divisor on `R/I`, and (iii) `(I+(X₀))/(X₀)=J`. When `k` is algebraically closed, the paper says a lift of an ideal with (1.3) describes s points in generic s-position. Over a non-algebraically-closed field, a reduced finite projective scheme need not consist of k-rational points. This caveat must remain visible when using a monomial lifting theorem to produce configurations.

### Graph invariants (§2, pp6–7; §3 Definition 3.1)

`S_n(d)` is the degree-d monomial graph, equivalently natural exponent vectors of total d, with distinct vertices adjacent when one unit is transferred from one coordinate to another. This equals the existing repository monomial/LCM adjacency. Its vertex count is `v_n(d)=binomial(d+n−1,n−1)`.

- Upward cliques: `{mX₁,…,mX_n}` for a degree-`d−1` monomial `m`.
- Downward cliques of size n: `{f/X₁,…,f/X_n}` where a degree-`d+1` monomial `f` is divisible by all variables, hence indexed by monomials of degree `d+1−n`.
- `α_n(d)` is the **maximum size** of a mutually nonadjacent vertex set, not the number of optimizing sets.
- `ρ_n(d)` is the minimum number of degree-`d−1` monomials whose multiples by the n variables cover degree d, equivalently the minimum number of upward cliques covering the graph. The source uses degree d here; it is the same invariant BV writes `ρ_n(d)` (not `ρ_n(d+1)` at the same graph degree).
- `τ_n(d)` is the minimum size of a vertex subset meeting **every upward clique**, not a cover of the vertex set by cliques.
- `θ_n(d)` is minimum number of arbitrary cliques covering the vertex set.
- `τ′_n(d)` is minimum size of a vertex subset meeting every **downward** clique; the prime is easily lost in OCR.

If d is too small for a downward clique or if `d−n<0`, the printed definitions do not supply a natural-number truncation convention. Any Lean translation of Theorem 2.7 must explicitly handle that boundary, not silently interpret negative degree as zero degree.

## Complete conjecture/question inventory

### GGR84-IGC-1D — generic Ideal Generation Conjecture

**Locator:** §1 “Ideal Generation Conjectures,” p2 through p3, equations (1.1) and (1.2). **Attribution:** `[G-O,II]`, A. Geramita and F. Orecchia, *Minimally Generating Ideals Defining Certain Tangent Cones*, J. Algebra 78(1) (1982), 36–57. The present paper recalls it, not introduces it.

**Source assertion:** “generically” the elements of `R₁I_d` are “as independent as possible” in `I_{d+1}`; explicitly

`dim_k(R₁I_d) = min((n+1) dim_k I_d, dim_k I_{d+1})`.

The source previously reports `I=(I_d,I_{d+1})`, and then states the equivalent generator formula (1.1)

`ν(I) = max(dim_k I_{d+1} − n dim_k I_d, dim_k I_d)`.

Substituting the known Hilbert function yields (1.2):

```
ν(I) = max(
  binomial(d+n+1,n) − n*binomial(d+n,n) + (n−1)*s,
  binomial(d+n,n) − s).
```

**Quantifier meaning:** for each admissible n,s (and the ambient field in which the generic configuration locus is being considered), this equality holds on a nonempty open subset of the generic-s-position locus. The paper says that finding **one** configuration in generic s-position with the equality suffices. This uses generic-rank/semicontinuity reasoning; it is not a claim that every such configuration works. The source does not state a characteristic-zero restriction. It begins with arbitrary k and explicitly uses infinite k for generic configurations and coordinate choices. A precise scheme-theoretic formulation over arbitrary fields, or a safe algebraically-closed-field specialization, needs to be labeled as such rather than silently declared to be the exact wording.

**Status in source:** historical conjecture with partial ranges proved by monomial lifting (Theorem 2.7(ii)); n=2 is reported handled by this method, p5. The equality-threshold case is reported already proved (see HIST-THRESHOLD). **No present-day openness claim is established.**

### GGR84-IGC-0D — Artinian Ideal Generation counterpart

**Locator:** §1 p3, equation (1.4), paragraph beginning “We say that J satisfies the 0-dimensional ideal generation conjecture.”

For `J ⊆ k[X₁,…,X_n]` with (1.3), define satisfaction by

`ν(J)=max(dim S_{d+1} − (n−1) dim J_d, dim J_d)`.

Here `dim S_{d+1}=binomial(d+n,n−1)`, so the displayed formula reads

`ν(J)=max(binomial(d+n,n−1) − (n−1)m, m)`.

The source immediately explains this as the elements of `S₁J_d` being as independent as possible in `S_{d+1}`. Equivalently the specific multiplication map

`S₁ ⊗ J_d → S_{d+1}`

has rank `min(n*m, binomial(d+n,n−1))`.

**Modality/quantifier warning:** this paragraph **defines satisfaction by a given ideal**. It does not assert that every ideal with Hilbert function (1.3) satisfies it. The program is to find such ideals, preferably liftable ones. An existence assertion over suitable fields/parameter ranges is a reader-explicit formalization of that program; a universal assertion over all J is not source-faithful. The source says a point ideal satisfying 1D IGC gives a reduction satisfying 0D IGC, but the converse requires liftability and the point/rationality caveats above.

**Equivalence justification:** since J vanishes below d and equals S above d, generators can be taken in degrees d,d+1; their number is `m + dim S_{d+1} − dim(S₁J_d)`. Substituting maximal rank gives exactly (1.4). This is a reader explanation of the source's equivalence, not an extra conjecture.

### GGR84-CMT-1D — generic Cohen–Macaulay Type Conjecture

**Locator:** §1 “Cohen-Macaulay Type Conjectures,” p4, equations (1.5),(1.6), continuing onto p5. **Attribution:** `[R]`, L. Roberts, *A Conjecture on Cohen-Macaulay Type*, C.R. Math. Rep. Acad. Sci. Canada III(1) (1981), 43–48.

The source says the multiplication-induced map

`φ : B_{d−1} → Hom_k(B₁,B_d)`

is **generically of maximum rank**, explicitly

`dim ker φ = max(0, dim B_{d−1} − (dim B₁)*(dim B_d))`.

It gives (1.5)

`r(A)=max(dim B_d, dim B_d + dim B_{d−1} − (dim B₁)*(dim B_d))`.

Writing this in n,s gives (1.6)

```
r(A)=max(
  s − binomial(d+n−1,n),
  (1−n)*s + n*binomial(d+n−1,n) − binomial(d+n−2,n)).
```

**Quantifiers:** same generic/nonempty-open modality as the 1D IGC, now for the last resolution rank; `d` retains its leastness definition, I is a distinct-point ideal in generic s-position, X₀ is regular, B is the actual Artinian reduction. The map cannot be replaced by a free linear map with the same dimensions. Generic IGC and generic CMT are separately stated; their generic open subsets are not claimed identical.

**Status in source:** conjecture with partial ranges proved in Theorem 2.7(i), including small-s exceptions to the method; n=2 is reported covered, p5; equality-threshold case already known. **No present-day status is established.**

### GGR84-CMT-0D — Artinian Type counterpart

**Locator:** p4 final paragraph and p5 opening.

For an Artinian homogeneous quotient B=S/J with (1.3), the source defines satisfaction by the right side of (1.5) for `r(B)`. Thus

`r(B) = h + max(0, binomial(d+n−2,n−1) − n*h)`

in the nontrivial d≥2 case; equivalently φ has maximal rank. Here the socle interpretation supplies the link between r(B) and the kernel. The same warning as IGC-0D applies: the source is defining a property of J, **not asserting it for every J**. Reduction preserves the property; lifting yields a 1D solution under the stated conditions.

### GGR84-HIST-THRESHOLD — conjectured values already proved

**Locator:** p2, paragraph “If s=…,” immediately before the strict-case assumption. **Attribution:** `[G-O,II]` and `[G-O,I]`.

For `s=binomial(d+n,n)`, the paper reports for **all configurations in generic s-position**

- `ν(I)=binomial(d+n,n−1)`,
- `r(A)=binomial(d+n−1,n−1)`.

“These were the conjectured values.” They are historical conjectural assertions reported **resolved**, not current open targets. Notice the first generator degree is d+1 here, since I_d=0; do not apply the strict-case `I_d≠0` setup unchanged. The formulas can also be checked directly from the Hilbert function of the regular Artinian reduction in this equality case.

### GGR84-QUAL-LIFTABILITY — knowledge gap, not a conjecture

**Locator:** p5, immediately before Theorem 1.8: “We know of no ideal which is not liftable!”

This is an explicitly stated absence of known counterexamples, not “every homogeneous ideal is liftable,” and no field/parameter universality is proposed there. Keep it qualitative. Definition 1.7 supplies the meaning of liftable; Theorem 1.8 supplies a genuine positive theorem for monomial ideals over infinite k. No additional conjecture should be manufactured from the exclamation.

### GGR84-QUAL-UNCOMPUTED-INVARIANTS — computation program

**Locator:** §3 opening p8.

The authors obtain exact values for α₃ and τ₃, “only inequalities” for ρ₃ and “scattered results” for n>3. This records incompleteness, not a precise formula conjecture or universal sharpness assertion. The 1984 absence of an exact ρ₃ formula must not be imported as present-day openness (BV later quotes Curtis's result). No question mark, labeled Question, further explicit conjecture, or concluding problem occurs after §1; §2 discusses the two existing families and §3 states results.

## Resolved claims and exact restrictions: full-paper cross-check

These are **reported results**, not additional open assertions. The principal conjecture specifications above are independent of the OCR-sensitive numerical items at the end of this section.

### §1 results and historical assertions

- p1: distinct rational points give homogeneous point primes, A has the stated Hilbert function definition; generic s-position is a nonempty open condition for infinite k, attributed to GOI.
- p2: A is Cohen–Macaulay of dimension one, has projective dimension n, resolution ranks give ν(I),r(A); generic-position alone does not fix those ranks (GM examples cited); generic values exist on nonempty open subsets. Equality-threshold ranks are recorded above. GOII is credited with generation in degrees d,d+1 in the strict case.
- pp3–4: regular hyperplane reduction preserves generator count and type; Hilbert function (1.3); socle only in degrees d−1,d and kernel description. These dependencies are part of the conjecture objects, not optional analogies.
- p5, Theorem 1.8 `[H, Thm.4.9]`: for infinite k, **every monomial ideal** J in S is liftable in the precise sense of Definition 1.7. The announcement attributes it to Hartshorne, *Connectedness of the Hilbert Scheme*, Publ. Math. IHÉS 29 (1966). It reports that n=2 conjectures can be proved this way, giving a new proof of a GM result; for n≥3 monomial lifting cannot handle all s. This is a limitation of a method, not a counterexample to either conjecture.

### §2 graph and method results

- p6, Remark 2.3: an n-colouring by weighted exponent sum modulo n bounds all clique sizes by n. Definitions 2.1,2.2 distinguish clique/maximal clique and proper colouring; Definition 2.4 calls an n-vertex maximal clique maximum.
- pp6–7, Remark 2.5: maximal cliques are upward cliques or the divisors `f/X_i` for the variables dividing a monomial f with at least three distinct variables. The extracted scan appears to put f in `S_{n+1}(d)`; that is incompatible with the surrounding degrees and with its subsequent correct downward indexing `S_n(d+1−n)`. **Do not copy that apparent degree/index typo without checking the scan/final version.** The intended ambient monomial for vertices of degree d is degree d+1 in n variables.
- p7, Theorem 2.7(i): write
  `s=binomial(d−1+n,n)+λ`, `0<λ<binomial(d−1+n,n−1)`.
  The one-dimensional CMT conjecture can be proved **by lifting monomial ideals iff**
  `(0<λ≤α_n(d−n)) OR (τ_n(d)≤λ<binomial(d−1+n,n−1))`.
  Negative `d−n` is a source boundary convention not spelled out; the first range should not be implemented using truncated natural subtraction.
- p7, Theorem 2.7(ii): write
  `s=binomial(d+n,n)−λ`, `0<λ<binomial(d−1+n,n−1)`.
  One-dimensional IGC can be proved **by lifting monomial ideals iff**
  `(0<λ≤α_n(d)) OR (ρ_n(d+1)≤λ<binomial(d−1+n,n−1))`.
  The two uses of λ are **different complementary parameterizations** (top Hilbert value versus degree-d ideal dimension); do not merge them. The short proof, p8, explicitly says outside these ranges the conjectures **may still be true** but this method cannot prove them.
- p8, Remark 2.8 table, columns d=0,1,2,3,4,5,6:
  - ρ₃: undefined dash, 1,3,4,6,9,12;
  - α₃: 1,1,3,4,6,7,10;
  - τ₃: undefined dash, 1,2,3,5,7,9.
- p8, Remark 2.8(a): for points in P³, monomial lifting proves CMT for all `s<55` except `s=5,12,22,23,24,39,40,41` (under standing s>n scope). The extracted source prints strict `<55` in (a).
- p8, Remark 2.8(b): monomial lifting proves IGC for all `s≤55` except `s=15,27,28,45,46,47,48` (same standing scope). These exceptions are **method failures**, not disproofs or assertions of general unresolved status.

### §3 results; OCR-sensitive formulas excluded as formalization targets

The following describes every displayed result so that none is mistaken for an omitted conjecture. Where the scan's bracket glyphs are uncertain, the limitation is retained instead of guessing a theorem.

- p9, Theorem 3.2, n≥2,d≥2, gives the chain
  `τ_n(d) ≤ v_n(d)/n ≤ α_n(d) ≤ θ_n(d) ≤ τ_n(d+1)`
  and
  `θ_n(d) ≤ ρ_n(d) = τ′_n(d+n−1) ≤ v_n(d)/n + ((n−1)/n)*v_{n−1}(d)`.
  Prime notation and θ were cross-checked across the two OCR passes; these are ordinary rational inequalities, not integer-division formulas.
- p9, Corollary 3.3: for fixed n the source says τ_n(d),α_n(d),ρ_n(d) are asymptotic to `v_n(d)/n` as d→∞. The displayed symbol in the scan/OCR resembles `v_n` badly; **do not replace this with `d^(n−1)/n`**, which would lose `(n−1)!`. The preceding two-sided bounds explain the intended `v_n(d)/n` expression for n≥2.
- p9 prose: `v₂(d)=d+1`, `τ₂(d)=floor((d+1)/2)`, and `α₂(d)=ρ₂(d)=ceil((d+1)/2)`. The prose explicitly defines the greatest/least integer conventions; ρ₂ is only defined in its positive-degree domain.
- p9, Theorem 3.4: gives exact τ₃ via integer rounding of `v₃(d)/3`; exact α₃ via integer rounding of `v₃(d)/3` for d≥0 except 2,4; and an upper bound for ρ₃(d) from a rounded `v₃(d+2)/3` minus 3 for d≥3. The small table confirms α₃(2)=3, α₃(4)=6 and at d=0 forces upward rounding in its generic α formula. **The floor/ceiling glyphs in the remaining formulas were not reliably recovered, so no exact formal statement of those rounded expressions is certified by this inventory.** They are labeled theorems, not conjectures.
- p9, Proposition 3.5: odd d gives `α₄(d)=θ₄(d)=v₄(d)/4`; even d gives `α₄(d)=v₄(d)/4+(3d+6)/8`. These are the previously known formulas used by BV, not new conjectural assertions.
- p9 final prose: for n≥2, `v_n(2)=n(n+1)/2`, `τ_n(2)=floor((n+1)/2)=ceil(n/2)`, `α_n(2)=ρ_n(2)=n`. The τ-value is also checked directly: a degree-two mixed monomial meets the two upward cliques indexed by its variables, while a square meets one, so meeting all n cliques needs exactly ceil(n/2) choices. This explains the scan's downward rounding, rather than guessing upward rounding from its damaged bracket.
- p10, Theorem 3.6: gives τ_n(3) by rounding `v_n(3)/n=(n²+3n+2)/6`; gives α_n(3) as an n-plus-product of rounded `(n−1)/3` and `n/2`, minus ε where ε=1 for n≡5 mod6 and 0 otherwise; gives ρ_n(3) by rounding `(n²+2n)/4`. The authors thank **D. de Caen** for the α and ρ expressions. **Rounding glyphs are not certified from the scan; these are excluded from formalization here, not converted to guessed exact formulas.**
- p10: bibliography contains GM, GOI, GOII, Hartshorne, Roberts, Sally, followed by authors' address and receipt date. No final conjecture follows the theorem.

## Formalization recommendations, non-equivalences, and blockers

### A source-faithful target is not the easiest propositional shadow

For IGC, the meaningful point statement is generic maximal rank of the **actual** polynomial multiplication map on the degree-d piece of the vanishing ideal of a configuration, with d determined by s,n. The exact source's genericity should ideally be represented by a nonempty Zariski-open subset of the generic-position configuration space. An existence-of-one-configuration formulation is explicitly supported by p3 and is a reasonable alternate target **provided the field, rationality, and generic-rank implication are specified**.

For CMT, retain the actual quotient algebra B and multiplication-induced φ. Giving a random finite-dimensional map of maximum rank with matching dimensions would make a trivial statement and lose the conjecture's content.

A safe restricted target over algebraically closed k is easier to state than the full field-sensitive source. It is only a **specialization**, not an automatically equivalent restatement of the paper. The parent should settle that scope before writer dispatch. No suggestion here is a Lean implementation or proof claim.

### The zero-dimensional paragraphs do not quantify universally

A concrete reader check shows why “every J with (1.3)” is wrong for **both** counterparts. Let n=2, d=2, s=4, and

`J=(x²,xy,y³) ⊆ k[x,y]`.

Then B has Hilbert function (1,2,1), so (1.3) holds; J₂ is spanned by x²,xy. But S₁J₂ has basis x³,x²y,xy², dimension 3 rather than the expected min(2·2,4)=4. J has three minimal generators rather than expected max(4−2,2)=2. Its socle is spanned by x (degree1) and y² (degree2), type2 rather than expected1. This is a reader counterexample to an **incorrect universal translation**, not a source disproof of the generic/existence conjectures.

### Arithmetic and boundary obligations

- Formulas involving differences of binomial coefficients or rank defects should initially be in ℤ/ℚ, or use proven nonnegativity before converting to ℕ. The second entry of a `max` can be negative; ℕ subtraction silently truncates. For example, the source's type formula is naturally `h+max(0,q−n*h)` in an ordered ring, with the truncation justified explicitly.
- `n` is projective dimension, while R has **n+1** variables and S has n. The monomial graph is in n variables, not n+1; mixing these changes every rank bound.
- Keep `s>n`, distinctness, rationality, all Hilbert-function degrees, **leastness** of d, the strict/equality threshold split, and X₀ regularity. Do not treat d as an arbitrary compatible index.
- Source statements concerning generic ranks use infinite-field/open-locus hypotheses; algebraically closedness appears explicitly when converting lifts to k-rational point configurations. No characteristic restriction is written; one must not invent characteristic zero as the original scope.
- Finite fields introduce existence/nonemptiness subtleties: a nonempty geometric open need not have a k-rational point. A scheme-theoretic generic statement and an existential k-rational configuration statement need not coincide there.
- `α` is independence **size**; maximal/maximum sets, optimizer counts, minimum covers, and hitting sets are separate objects. Theorem 2.7's exclusion ranges cannot be recast as failures of IGC/CMT.
- The monomial-lifting theorem's radicality requirement is essential. A general Artinian quotient of the right Hilbert function need not be the hyperplane reduction of a reduced rational point configuration.

### Selection/exclusion handoff

- **Selected paper:** GGR 1984 only.
- **Precise source conjectural assertions retained:** IGC-1D, its 0D satisfaction/existence program; CMT-1D, its 0D satisfaction/existence program; historically resolved threshold values with their stronger all-generic-position quantifier.
- **Qualitative only:** absence of known nonliftable ideals; incomplete graph-invariant computations; aspiration to solve point problems through Artinian monomial lifts.
- **Excluded paper:** CHVT2001, retrieval blocked. Its abstract has not been promoted to a statement inventory.
- **Not selected:** BV's ambiguous explicit-bijection question (already round2), the authors' IGC tutorial, GGR1986 full-proof version, cited GO/R originals, and any later-resolution source. No further fallback was followed without parent consultation.
- **Writer readiness:** the exact multiplication-rank assertions and generator/type formulas above are available for a source-linked historical formalization. A writer still needs the parent's decision on which family, field/genericity modality, and modern status to target. The numerical §3 scan-bracket formulas are **not** certified writer inputs.


## Final implementation disposition (parent integration, supersedes writer readiness)

Reading completeness does not imply statement-formalization completeness. All
four precise original-source records are **blocked**: the available Lean module
contains only chart-specialized partial artifacts, and no full-source equivalence
has been proved for any one of them. The two generic claims need projective/open
and source-invariant bridges; the threshold claims also lack arbitrary-field
projective coverage, with genuine finite-field cases absent from the chart.
The original source statement fields remain unchanged. Exact partial declaration
links are in manifest notes and Round3Lean.md. Four specialized admissions are
tracked separately, not as completed source formalizations. With the two
qualitative items, all six GGR source records are blocked; this does not erase
the complete ten-page source inventory or its recovered precise statements.
