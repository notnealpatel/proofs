# Source inventory: Machacek, *Unique maximum independent sets in graphs on monomials of a fixed degree*

## Source and coverage

Primary source inspected: John Machacek, arXiv:2010.11112v2 (submitted 21 October 2020; v2 dated 14 March 2021), `main.tex`. The local source is `/tmp/yah/dl/01a17150-ed55-71aa-ab8a-e84987b5d2e7/arXiv-2010-11112/main.tex` (767 lines; SHA-256 `62a96860ebab941c105754ef33d5c8be8f54fcfbf97990b5fe1a818548037c3f`). I read lines 1–767 in order, including both proofs, all figure captions, concluding prose, and the bibliography commands. The arXiv record describes v2 as containing minor typographical corrections and as the shortened version accepted for XI LAGOS 2021. Only `main.tex` was present in the retrieved source directory; bibliography entries (`refs.bib`) were not retrieved, so cited works and their exact statements were not independently checked.

No `question` or `problem` environment is used. (`question` is declared at line 18.) All explicit conjectures and prose open directions found are inventoried below. Abstract lines 36–40 and introduction lines 43–56 repeat the later domination conjecture and describe the general subject; they do not add distinct conjectures. Line 46 calls finding and understanding maximum independent sets an “important problem” in broad graph-theoretic and algorithmic terms, but gives no paper-specific hypotheses or proposed conclusion.

## Definition map

- Lines 58–67: for a field `F`, `R_n = F[x_1,…,x_n]`; `S_n(d)` is the set of degree-`d` monomials. `G_n(d)` has vertex set `S_n(d)` and an edge `{f,g}` exactly when `deg(lcm(f,g)) = d+1`. Equivalently, vertices are exponent vectors in `ℕ^n` whose coordinate sum is exactly `d`, with adjacency exactly at `L₁` distance `2`. The combinatorial graph does not depend on the field. The paper’s conjectures use `n ≥ 1`, `d ≥ 0`.
- Lines 69–76: `α_n(d) = α(G_n(d))` is the *size* of a maximum independent set; bold `a_n(d)` (`\a_n(d)` in the source) is the *number of distinct maximum independent vertex sets*. These must not be conflated.
- Lines 64–67: `G_3(d)` is a triangular grid graph and `G_4(d)` a tetrahedral grid graph.
- Lines 655–662: a `k`-dominating set `D` makes each vertex outside `D` adjacent to at least `k` vertices of `D`; usual domination is `k=1`. “Maximal independent” and “maximum independent” are different notions.
- Lines 707–710: `γ_n(d)=γ(G_n(d))` is the minimum size of a dominating set and `i_n(d)=i(G_n(d))` is the minimum size of a dominating set that is independent. Thus always `γ_n(d) ≤ i_n(d)`.
- Periodicity requires an interpretation: “the sequence `{a_n(d)}_{d≥N}` is `n`-periodic” (lines 607–610) naturally means `a_n(d+n)=a_n(d)` for every `d≥N`. It says that `n` is a period, not necessarily the least period.

## Explicit conjectures and open research items

### 1. Howroyd’s OEIS conjecture — Conjecture 1.1, `conj:AH`

**Stable inventory ID:** `MACHACEK-2021-CONJ-1.1-AH`.

**Locator:** Introduction, lines 121–133; attributed to A. Howroyd in OEIS A297557.

**Source statement:** the tail `{bold a_3(d)}_{d≥9}` is 3-periodic, with `bold a_3(9)=1`, `bold a_3(10)=27`, and `bold a_3(11)=27`; equivalently,

- for every integer `d ≥ 9`, if `d ≡ 0 (mod 3)`, then `bold a_3(d)=1`;
- for every integer `d ≥ 9`, if `d ≢ 0 (mod 3)`, then `bold a_3(d)=27`.

The object is specifically the number of maximum independent sets of the fixed-degree monomial graph `G_3(d)`, not its independence number `α_3(d)`.

**Status in this source:** Theorem 2.1, `thm:triangle` (lines 165–219), proves the residue-0 part for `d≥9` (indeed it states `bold a_3(d)=1` for all nonnegative multiples of 3 except `d=6`). The two residue classes asserted to have value 27 remain conjectural here. Figure 2 records the exception `bold a_3(6)=2` (lines 217–219 and caption lines 266–267).

### 2. Odd-degree `G_4` values and larger-`n` analogues — prose open gap

**Stable inventory IDs:** `MACHACEK-2021-PROSE-ODD-A4` for the odd-`d` `a_4` gap, and `MACHACEK-2021-PROSE-LARGER-N` for the broader larger-`n` sentence.

**Locator:** Introduction, lines 138–140.

Theorem 3.1, `thm:4`, proves `bold a_4(d)=1` for even `d` (lines 511–592). The author says there is “neither a proven nor conjectural value” of `bold a_4(d)` for odd `d`, and that analogous problems for larger `n` are open. The sentence does not propose a value for odd `d`; it must not be converted into a conjecture. “Analogous problems” is broad in this paragraph, but Section 4.1 makes the intended uniqueness/periodicity directions explicit in the next two conjectures.

### 3. Eventual uniqueness on multiples of `n` — Conjecture 4.1, `conj:1`

**Stable inventory ID:** `MACHACEK-2021-CONJ-4.1-UNIQUE`.

**Locator:** Section 4.1, “Periodicity and larger values of `n`,” lines 598–605.

Exact quantifier order:

`∀ n ≥ 1, ∃ N ≥ 0, ∀ d ≥ N, (d ≡ 0 (mod n) → bold a_n(d)=1)`.

`N` may depend on `n`; there is no uniform threshold, and no conclusion is asserted for other residue classes. Lines 612–615 say it holds for `n=1,2` and that Theorems 2.1 and 3.1 establish it for `n=3,4`.

### 4. Eventual `n`-periodicity — Conjecture 4.2, `conj:period`

**Stable inventory ID:** `MACHACEK-2021-CONJ-4.2-PERIOD`.

**Locator:** Section 4.1, lines 607–610.

Exact quantifier order:

`∀ n ≥ 1, ∃ N ≥ 0` such that the tail `{bold a_n(d)}_{d≥N}` is `n`-periodic (naturally, `∀ d≥N, bold a_n(d+n)=bold a_n(d)`).

The conjecture gives neither a threshold formula nor the values on the residue classes. Lines 612–614 say it holds for `n=1,2`. See the “exactly” error below: Howroyd’s explicitly valued conjecture is strictly stronger than the `n=3, N=9` periodicity instance.

### 5. Computation and an `α_5` formula — prose research requests

**Stable inventory IDs:** `MACHACEK-2021-PROSE-COMPUTE-NGE4` (further computation) and `MACHACEK-2021-PROSE-ALPHA5-FORMULA` (formula request).

**Locator:** Section 4.1, lines 618–630.

- Lines 618–624 display computed beginnings of `bold a_4` and `bold a_5`, say this is as far as the author could compute, and explicitly state that further computation for `n≥4` “would be valuable” for testing Conjectures 4.1 and 4.2 and could be interesting in its own right. This is a computation request, not a conjectured closed form.
- Lines 626–630 say that a formula for the independence number `α_5(d)`, analogous to the known `α_3` and `α_4` formulas, would be helpful for treating `n=5`, and that the author knows no such formula. This is an open formula problem scoped to `α_5`, not bold `a_5`. The displayed values have an indexing error discussed below.

### 6. Domination equals independent domination — Conjecture 4.6, `conj:igamma`

**Stable inventory ID:** `MACHACEK-2021-CONJ-4.6-DOMINATION`.

**Locator:** Section 4.2, lines 707–714 and 741–744. The abstract (lines 36–40) and introduction (lines 47–52) preview the same conjecture.

Exact statement:

`∀ n ≥ 1, ∀ d ≥ 0, i_n(d)=γ_n(d)`.

This concerns the whole graph `G_n(d)`, not every induced subgraph. Lines 753–761 prove that the stronger “domination perfect” property is false for `n≥3,d≥4`; that proposition is not a counterexample to Conjecture 4.6.

**Status in this source:** lines 746–751 say the equality conjecture is easy for `n=1,2`; for `n≥3` it remains conjectural. The source’s knowledge claim is version-relative, not a present-day literature-wide claim.

### 7. Wagon’s historical domination-number conjecture — unnumbered prose conjecture

**Stable inventory IDs:** `MACHACEK-2021-HIST-WAGON-GAMMA3` for Wagon’s formula and `MACHACEK-2021-PROSE-DOMINATION-FORMULAS` for the subsequent no-formula/open-bound report.

**Locator:** Section 4.2, lines 746–751; attributed to Wagon, citation `chess`.

Exact statement:

`∀ d ≥ 14, γ_3(d) = floor((d^2 + 7d - 23)/14)`.

The lower bound `d≥14` makes the numerator positive, so translating the displayed integer expression does not require ambiguous truncated natural subtraction. This is a conjecture about `γ_3`, not `i_3`, although Conjecture 4.6 would transfer the value to `i_3` if both held. The source then says that, to the author’s knowledge, neither `γ_n(d)` nor `i_n(d)` has a proven formula for `n≥3`, and that the cited upper bound for `γ_3(d)` is not tight. This is a source-time knowledge report; it was not independently checked against the cited bibliography.

## Checked source errors and fidelity hazards

1. **`α_5` values omit the `d=1` term (lines 628–630).** The text says the values of `{α_5(d)}_{d≥0}` are `1,5,7,16,26,…`. But `G_5(1)=K_5`, so `α_5(1)=1`; also `α_5(0)=1`. A consecutively indexed list from `d=0` must begin `1,1,5,…`. The display plausibly lists `d=0,2,3,4,5` and accidentally omits the second `1`; the source gives no alternative indexing. Later entries were not independently recomputed.

2. **Unsupported `n=0` boundary in Proposition 4.3 (lines 632–650).** The proposition says `n≥0` and `bold a_n(1)=n`. The paper otherwise defines and conjectures with `n≥1`. If the exponent-vector definition is extended to `n=0`, `G_0(1)` is the empty graph, whose unique maximum independent set is the empty set, so `bold a_0(1)=1`, not `0`. If zero-variable graphs are outside the intended domain, the statement is simply ill-posed there. The natural repair is `n≥1`. In the proof, line 641 says “For `n=2` we claim that `bold a_n(2)=1`”; context and the ensuing general-`n` argument show this is almost certainly “For `d=2`.”

3. **Howroyd is not “exactly” generic periodicity (line 616).** Conjecture 4.2 at `n=3,N=9` only gives period 3. It does not prescribe the residue values `1,27,27`. Even adding Conjecture 4.1 supplies only the value 1 on multiples of 3. Thus Howroyd’s Conjecture 1.1 *implies and strengthens*, rather than is exactly, that periodicity instance.

4. **Tetrahedral proof deletion typo (lines 518–522).** Here `X` is the exponent-`x_1=0` layer, `Y` the exponent-`x_1=1` layer, and `G'=G\X`. The source defines `G''=G\Y` but claims `G''≅G_4(d-2)` and uses an `X∪Y` deletion count. `G\Y` retains both the `x_1=0` and `x_1≥2` layers and is not that graph. The intended definition is `G''=G'\Y = G\(X∪Y)`; subtracting `x_1^2` then identifies its vertices with degree-`d-2` monomials and preserves adjacency.

5. **“Maximal”/“maximum” is inconsistent.** The running-title argument at line 27, Figure 4 caption at line 507, and Corollary 4.4 at lines 665–667 say “unique maximal independent set(s),” while the title, Theorems 2.1/3.1, and `bold a_n` concern unique *maximum* independent sets. The cited implication to 2-domination uses uniqueness of a maximum set, not mere maximality. These occurrences should not be used as a stronger unique-maximal claim.

6. **Minor TeX/transcription issues:** line 83 has `1 ≤ 1 ≤ n` where the set-builder index must be `1 ≤ i ≤ n`; Wagon’s formula at line 748 contains a stray `\` plus tab before `\left`; line 759 has a double comma in the displayed vertex set. These do not change the intended conjectures but are relevant to literal source extraction.

7. **The abstract drops the `d=6` exception.** Line 38 says without qualification that `n=3` and `3∣d` gives a unique maximum independent set. Theorem 2.1 excludes `d=6`, and Figure 2 explicitly gives two maximum independent sets there. Use the theorem, not the abstract, for the exact result.

8. **The triangular induction deletion is false as written (lines 206–213).** For `d=3k`, the proof defines a boundary independent set `J` of size `3k=d` and asserts `G'''=G_3(d)\J ≅ G_3(d-3)`. Vertex counts already refute this: `|V(G_3(d)\J)| = binom(d+2,2)-d`, whereas `|V(G_3(d-3))| = binom(d-1,2)`, differing by `2d`. The intended deletion may involve a boundary or neighborhood rather than only `J`, but no repair was established here. Consequently the source’s induction step should not be imported as a verified proof.

9. **Proposition 4.5 needs an `r` range (lines 672–704).** The claimed criterion that `G_n(d)` is `K_{1,r}`-free iff `d<r` or `n<r` is false at `r=1`: for `n=1,d≥1`, `G_1(d)` is a single vertex and hence `K_{1,1}`-free, while the displayed right side is false. The proof’s construction also degenerates at `r=1`; `r≥2` is the apparent intended hypothesis. Line 699 additionally refers to an undefined set `X`, evidently meant to be the displayed vertices. This proposition is supporting context, not one of the paper’s open claims.

The proof of Theorem 3.1 also compresses several uniqueness/restriction arguments into prose (especially lines 568–588). This note records what the source claims and the clear deletion errors; it does not certify every proof step or supply a Lean proof.

## Repository overlap search

I searched the full text of the checked-out `Proofs/` and `Palomar/` trees, first with narrow identifiers and then with semantic patterns. Scope included Lean, Markdown, TeX, YAML, and JSON where relevant; no files outside these two trees were used for the overlap conclusion.

- Direct identifiers/names: `A297557`, `A053307`, `Machacek`, `Howroyd`, `spreading number`, `triangular grid graph`, `tetrahedral grid graph`. There was no occurrence of A297557, Machacek, or the named graph family. The Howroyd matches were unrelated OEIS problems (for example A087412, A128391, A128392, A152020).
- Definitional phrases: fixed-degree monomials, monomial/LCM degree adjacency, Manhattan or `L₁` distance 2, maximum/unique maximum independent sets, independence-number counts, independent domination, and domination equality. Searches for tuple/function-to-`ℕ` vertices with a fixed coordinate sum and distance 2 were also run. The hits were unrelated polynomial monomials, Euclidean distance arguments, or arbitrary-graph material.
- Candidate files inspected rather than dismissed by filename alone: `Proofs/Combinatorics/IndependencePolynomial.lean` and `IndependencePolynomialDegree.lean` count independent sets in arbitrary graphs for a different Erdos candidate; `Proofs/Sorry/Combinatorics/CounterexampleTeschnerBondageYavari.lean` defines domination number for a particular bondage-number counterexample but has no independent-domination equality; `Proofs/Combinatorics/StemockEquitableTotalColouring.lean` contains fixed-sum `Fin 4 → ℕ` profiles for an unrelated coloring argument. The “maximum independent set” hit in `Proofs/Erdos/Erdos20/Mishra26.tex` is an unrelated sunflower bound.

Result: no existing formalization or notes for A297557, the degree-`d` monomial `L₁=2` graph, its number of maximum independent sets, or `i_n(d)=γ_n(d)` were found in the inspected repository scope. This is only a checked-worktree overlap result, not a global or literature-wide novelty claim.

## Formalization blockers (no Lean implementation attempted)

- Fix `n≥1,d≥0` before defining the finite vertex type; do not inherit Proposition 4.3’s erroneous `n≥0` support.
- Keep `α_n(d)` (a cardinality) separate from bold `a_n(d)` (a count of maximizing vertex subsets). Defining the latter requires a finite set of independent subsets and a maximum-size predicate.
- State tail periodicity explicitly as `∀d≥N, a_n(d+n)=a_n(d)` and decide whether “periodic” merely means period `n` (the faithful reading) rather than least period exactly `n`.
- Preserve quantifier order `∀n ∃N ∀d`; do not choose one global `N`.
- The source offers equivalent monomial and exponent-vector presentations, but a formal equivalence must prove that equal total degree plus `deg(lcm)=d+1` is equivalent to `L₁=2`.
- Domination minima need finite/nonempty conventions. For the source’s `n≥1` graphs, the vertex type is nonempty for all `d≥0`, avoiding the `n=0` empty-graph ambiguity.
- Any use of Theorems 2.1 or 3.1 must address the false deletion isomorphisms identified above; for Theorem 3.1, repair `G''` to delete both `X` and `Y` and expand the compressed slice-uniqueness arguments rather than treating the prose as an implemented proof.
