# Round 2 primary-source audit: Booker–Irvine, *The Euclid–Mullin graph*

## Provenance, reason, scope, and completed reading

- This is the **one newly selected primary paper** for responsibility A. It follows the
  accepted round-1 frontier `arXiv:1508.03039`: Booker's 2016 variant paper cites the
  graph paper, and both discuss the actual ordinary `1 + product` construction.
  No second primary paper was selected or fetched. OpenAlex traversal is parent-owned.
- Authors: Andrew R. Booker and Sean A. Irvine. Pinned version:
  **arXiv:1508.03039v2**, revised **6 March 2016** (v1 submitted 12 August 2015).
  Canonical URL: <https://arxiv.org/abs/1508.03039v2>.
- Primary source fetched with `tool_arxiv` first at the frontier locator and then
  explicitly at `1508.03039v2`. Exact pinned text:
  `/tmp/yah/dl/01a17150-ed55-71aa-ab8a-e84987b5d2e7/arXiv-1508-03039-v2/emgraph.tex`.
  It has **1,758 lines, 72,498 bytes**, SHA256
  `26419bfa6c19b964e1bf4f8f13e68121734d0708fdd63d603d482e201da25861`.
  The unversioned retrieval has the identical hash; the explicit v2 request pins it.
- Abstract-page metadata saved at
  `/tmp/yah/dl/01a17150-ed55-71aa-ab8a-e84987b5d2e7/fetch-1792905472410-9c2ec97.html`
  identifies v2 and both submission dates. This metadata establishes version identity,
  not the paper's mathematical claims.
- **Complete available primary text read**, in order, in chunks 1–230, 231–470,
  471–730, 731–990, 991–1250, 1251–1500, and 1501–1758. The first two chunks were
  read from the byte-identical unversioned artifact. This includes abstract,
  Introduction, all of §2 and its lengthy proofs, tables, the commented text diagram,
  §3 numerical results, every §4 bullet and its side clauses, final sequence-computation
  paragraph, and the entire bibliography through `\end{document}`. A first whole-file
  tool call overflowed; it was not mistaken for completed reading.
- **Retrieval limits:** the arXiv tool supplied only TeX, not the external figure files
  `g1`, `gn`; their captions and the TeX text diagram were available and read. No
  assertion here relies on inspecting missing graphic pixels. No journal comparison,
  v1 comparison, current literature status survey, or reading of cited papers is claimed.
  Complete inventory means this pinned available primary text, not the whole literature.

## Actual object and convention map

`G_n` is introduced at lines 89–100 for integer labels, then used with **positive** roots
at lines 153–157 and throughout the arithmetic arguments. We model that domain as `ℕ`
with positive roots. A legal edge multiplies the current node `m` by a **prime** `p | m+1`.
This is ordinary Euclid, NOT the complementary-subset Chua graph. Distinct prime divisors,
not their multiplicities, label the children. The root of `G_1` is 1 at level 0.

A finite path has its genuine ordered prime labels `P`; its endpoint is `n * P.prod`.
The same prime cannot be repeated, or divide the root: once it divides a node, it cannot
divide that node plus one. Consequently all paths from a fixed root to a common endpoint
have the same length; levels count **distinct node values**, not paths. `GraphClaims.lean`
implements finite prime-divisor child sets and path lists separately, and **proves their
exact level-membership equivalence**. It imports, rather than redefines, the accepted
ordinary orbit and proves `ordinaryProduct_mem_level`.

For prime tuples, source Definition 2.1 (lines 176–199) defines congruence-equivalence,
modulus, and multiplicity. Lemma 2.2 (lines 201–277) proves equivalence iff the positive
root sets `N(P)` agree, and multiplicity equals the number of paths at any root in `N(P)`.
We use the latter actual-path formulation, not an invented tuple relation. Definition 2.7
(lines 661–669) excludes all interior meetings for an irreducible pair. Ordered pairs
represent each unordered loop twice, which does not affect infinitude or the even-modulus
proportion. We do **not** count arbitrary common extensions of the same loop as new loops:
interior meetings are excluded. The CRT/congruence-to-path equivalence is source-proved,
but its general converse has not yet been kernel-translated here; this is an explicit
representation bridge, not an additional conjecture admission.

## Complete open/conjectural inventory

This deliberately fine-grained inventory has **26 rows**: **17 admitted assertions**,
**3 duplicate/reformulation rows**, and **6 blocked questions/heuristic estimates**.
Two assertions carry printed `conjecture` environments (2.6 and 2.17); other assertions
are explicit prose expectations or positively motivated questions. Rows are source-local,
not claims that all 17 assertions are logically independent. All declarations below are in
`EuclidMullinGraphClaims` in `GraphClaims.lean` unless explicitly linked to round 1.

| ID | Primary anchor (TeX lines) | Complete content and disposition |
|---|---|---|
| I01 | §1 ¶1, “question for the first sequence remains open”, 63–72 | Does the fixed least-factor Euclid–Mullin sequence contain every prime? **Duplicate** `booker2016:C1`, declaration `EuclidMullinClaims.euclidMullin_covers_every_prime`. The historical largest-factor question is answered negatively, not a new open assertion. |
| G01 | §1 ¶2, “does the graph contain every prime?”, 74–82; §4 bullet 1, 1511–1515 | **Every prime occurs as an edge somewhere in `G_1`**. Authors say very likely; finite verification below `10^9` is not a proof. Admission `graph_contains_every_prime` quantifies a reachable parent node `n` with `p | n+1`. This does not assert a single path covers all primes. |
| G02 | §1 ¶3, “how the number of nodes grows at each level (or ... if it does grow!)”, 84–87 | **Duplicate umbrella question**, refined in §4 into G13/G14/G15. Not promoted to monotonicity, which is not asserted. |
| G03 | §1 after Theorem 1.1, “we suspect that any node of lower level ... unique path”, 133–138 | Every node of level **strictly less than 21** has a unique root path. Admission `unique_paths_below_level_twenty_one`; one legal path has length `<21`, and all other paths to the same endpoint must equal it. Root's empty path included. |
| G04 | §2.1.2 “By standard conjectures (Schinzel's Hypothesis) ...”, 624–630 | Infinitely many positive integers `x` simultaneously make `x²+x+1`, `x²+1`, `x³+x²+2x+1` prime. Admission `infinitely_many_simultaneous_prime_values`. Schinzel is context, not a new universal hypothesis added to the statement. |
| G05 | **Conjecture 2.6**, 631–633 | Infinitely many ordered distinct-prime triples have multiplicity `>1`. Admission `infinitely_many_multiple_triples`, using actual equivalent path tuples; not replaced by unbounded integer triples. |
| G06 | paragraph after Conjecture 2.6, 634–642 | For a fixed `c>0`, number of multiple ordered triples with **strict** modulus `<X` equals `(c+o(1)) X^(1/7)/(log X)^3` as real `X→∞`. Admission `multiple_triples_asymptotic`. Ratio tends to an existential positive fixed `c`; the exponent is not rounded. G06 strengthens G05, not a duplicate statement. |
| G07 | §2.4 “nodes of the right-most branch ... each residue class ... equal frequency”, 1387–1397 | Nodes of the genuine **largest-factor branch** equidistribute among units modulo the fixed `115908845`. Admission `rightmost_branch_equidistribution`: for each canonical unit representative the prefix-visit frequency tends to `1/φ(M)`. It is not a claim for all moduli or all graph branches. |
| G08 | same paragraph, 1397–1400 | Four listed classes jointly occur with frequency `4/φ(115908845)=1/19008000`. **Duplicate consequence/specialization** of G07; retain this numerical clause, do not count a separate admitted assertion. |
| G09 | **Conjecture 2.17**, 1401–1403 | `G_1` contains infinitely many loops. Admission `infinitely_many_loops` concerns the infinite set of actual reachable based irreducible path pairs, not merely infinitely many arbitrary roots in other graphs `G_n`. |
| G10 | §2.4 after Table 2.3, “each of the residue classes N(P) ... met infinitely often”, 1431–1434 | Every one of the **42** progressions under **18** moduli in Table 2.3 contains infinitely many **distinct** nodes of `G_1`. Admission `table_progressions_met_infinitely_often`; the full table is literally stored in `tableProgressions`. No strengthening to every possible `N(P)`. |
| G11 | same paragraph, “roughly one out of every million nodes ...”, 1438–1443 | A rough probability on “the sub-graph of nodes co-prime to 2813785”. **Blocked**: no distribution/exhaustion of graph nodes or precise limiting density is specified; do not select an arbitrary ordering. Exact density of the two unit residue classes is motivating arithmetic, not a graph-density theorem. |
| G12 | §3 Table 3.1 and “we expect ... no more than one million nodes remaining ... at most 50 thousand ...”, 1454–1494 | Two explicit numerical expectations preserved as the conjunction `computed_level_count_upper_bounds`: total distinct-node counts on levels 0–17 are at most **4,357,759** and on levels 0–16 at most **857,458**. This derived restatement adds the source-reported known totals **3,357,759** / **807,458** to the expected unseen bounds **1,000,000** / **50,000**. The table’s `≤4` denotes one node at each level 0–4. The admitted target does NOT certify the partial dataset. Independent review corrected the initial overblocking of these precise clauses. |
| G12q | same passage, 1491–1500 | “Fewer still” unseen nodes are coprime to 5 and 13, and it seems unlikely any gives a lower loop. **Blocked qualitative residual**: no numerical bound is specified for the coprime subset and “unlikely” gives no separate exact probability; the structural no-lower-loop expectation is already G03. Lack of the full certified computation is a proof/evidence limit, not a reason to drop G12’s exact numerical expectations. |
| G13 | §4 bullet 2, “leads to the conjecture that ...”, 1558–1560 | `X_(k+1)/X_k = (1+o(1)) sqrt(2k)`, `k→∞`. Admission `level_count_ratio_asymptotic`, using exact finite distinct-node level counts. Positivity `levelCount_pos` is proved, so division is not hiding an empty-level degeneracy. |
| G14 | same sentence, “or equivalently ...”, 1560–1561 | `log X_k = k/2 * (log(2k/e)+o(1))`. Admission `log_level_count_asymptotic` states the printed error limit exactly. **Not actually equivalent in general** to G13: a small cumulative/logarithmic error need not control successive ratios. We retain both printed assertions, do not prove or assume a false reverse implication, and do not misencode the weaker `log X_k ~ (k/2)log(2k/e)` instead. |
| G15 | following paragraph, “not even known that X_k is unbounded”, 1562–1564 | Explicitly open weaker question: unbounded distinct level sizes. Admission `level_counts_unbounded`. It is a weaker target of G13, not equivalent to that asymptotic and not automatically implied by infinitude of the whole graph. |
| G16 | §4 bullet 3 heading, 1569–1571 | Arbitrarily long finite chains of nodes each with **one child**. Admission `arbitrarily_long_one_child_chains`. Length counts edges/initial nodes; the last endpoint is unrestricted. |
| G17 | same bullet, “One ... conceivable way ... fail ... n+1 is prime for every node ... sufficiently large level along the path”; “All numerics ... pathology does not occur over Z”, 1572–1583 | Tentative numerical expectation: **no** actual infinite root path eventually has `n+1` prime at every node. Admission `no_eventually_prime_successor_path` spells out `∀ path, ∀ K, ∃ k≥K` with a nonprime successor. Not a claim that every node has composite successor, and not implied merely by G16/G18. The analogous phenomenon over `F_p[x]` is reported to occur, not conjectured away. |
| G18 | same bullet, “interesting question whether ... chains ... n such that n+1 is prime”, 1582–1584; positive expectation 1595–1598 | Arbitrarily long **prime-successor** chains. Admission `arbitrarily_long_prime_successor_chains`. Kept separate from G16 because a node can have one child when `n+1` is a proper prime power, not necessarily prime. The source's numerical/probability discussion blurs this distinction; our types do not. |
| G19 | same bullet, “might expect ℓ as large as about ...”, 1598–1599 | Longest-chain scale about `sqrt(k log k/log 2)` at level `k`. **Blocked**: “as large as about” specifies neither a maximum nor limsup/equality/one-sided error. Likewise “typical” node size and independent random `θ_k` prose do not define a distribution on the actual deterministic graph. |
| G20 | §4 bullet 4, “Is G_1 planar?”, 1614–1623 | **Blocked polarity-free question**. Definition `graphIsPlanar` gives the genuine existence-of-plane-drawing proposition (simple continuous arcs meeting only at shared endpoints). We do not invent an admitted assertion of it or its negation. |
| G21 | same bullet side clause, 1619–1621 | Is divisibility of the modulus by 6 necessary for progressions producing nonplanar `G_n`? **Blocked**: interrogative with no proposed polarity, and the class/normalization of all “progressions ... leading to non-planar graphs” is not defined. It would be unfaithful to pick one universal condition and answer it. |
| G22 | §4 final bullet heading, 1624–1625 | Ask asymptotic growth of **number of irreducible pairs** of modulus `≤X`. **Blocked unspecific question**: no formula for this pair-count is proposed. It must not be silently equated to G23's count of distinct moduli. We define the actual pair count for G24, but leave the unspecified growth problem open. |
| G23 | §4 final bullet, (4.2) and “perhaps asymptotic to c X^(5/8)”, 1626–1635 | Number of **distinct positive moduli** `q≤X` admitting at least one irreducible pair is asymptotic to `c X^(5/8)` for some fixed `c>0`. Admission `irreducible_moduli_asymptotic`; `irreducibleModulusCount` follows the displayed set in (4.2), despite the pair-count wording of the heading. |
| G24 | final bullet last sentence, 1635–1638 | Almost all irreducible **pairs**, counted up to modulus `X`, have even modulus. Admission `almost_all_irreducible_pairs_even`, ratio of ordered even-modulus pairs to all ordered pairs tends to 1. No swap to counting moduli, and no numerical rate invented. |

### Other prose inspected and intentionally not turned into open claims

- Theorem 1.1 exhibits two level-21 collisions. It is a **proved** result, not the G03
  conjecture. The long explicit products and the swap of 73/593 are retained in the
  primary text; this batch does not claim a Lean verification of those large factors.
- Theorem 2.5 classifies integer triples; Proposition 2.4 classifies prime triples;
  Proposition 2.10 classifies multiple quadruples; Theorem 2.15 proves existence of
  irreducible pairs in some `G_n`, with `k≤13` in one clause. None settles loops in `G_1`.
- The squarefree-value and additive-function results used in proofs are reported as
  proved/cited, not newly conjectural. No stronger hypothesis from those citations
  is silently assumed for the open assertions.
- The source's independent-uniform-`θ_k` model has an almost-sure limit asserted as an
  elementary **result about that auxiliary random model**, not an open assertion on
  actual paths. We do not replace actual nodes by independently sampled surrogates.
- Detailed factorization-resource reports, the remaining 253-digit composite, and
  final Table 4.2's known sequence terms are finite computation reports. The final
  “unlikely ... factor of less than 45 digits” (1678–1679) is a probabilistic assessment
  of those unsupplied blocking composites, not a new universal number-theory conjecture.
  The source does not assert their primality.
- “No lower loop” and “every progression met at least once” numerical statements are
  evidence limitations/computation reports. They are not proofs of G03 or G10.

## C2 seed scope: outcome of this new evidence

Accepted `booker2016:C2` is **preserved unchanged**. This paper defines `G_1` and its
edge coverage but **never asks for a single infinite path from 1 containing every prime**.
Graph coverage is a union over different finite paths. It neither resolves the 2016
sentence's finite-seed ambiguity nor justifies replacing its existential seed by empty
seed, let alone every seed. Accordingly **no separately labeled clarified C2 variant**
was added. `graph_contains_every_prime` is its own G01 graph statement. If `P` is the
finite seed and `S = P.prod id`, a covering seeded ordinary path implies that every
prime **outside `P`** occurs as an edge in `G_S`. Seed primes never occur as edges
in `G_S`: every reachable node is divisible by each seed prime, so its successor
integer is not. All-prime edge coverage follows from a covering path only in the
empty-seed case. The root `S` need not be reachable in `G_1`. No converse or common
empty-root covering path has been asserted here. This seed-exception correction
was identified by the independent Round-2 source reviewer.

## Semantic deduplication and evidence scope

Before new definitions, I read round-1 `EuclidMullin.lean`, `manifest.json`, and all
three source/Lean/semantic audits, plus `Research.md`. The imported actual ordinary orbit
is reused and connected to levels. Round-1 claims C3–C5 concern Chua's different graph
and a residue set, not the structural statements here. C1 is I01's genuine duplicate.
C2's one-path coverage is **not** G01 union-of-paths coverage; the quantifier order differs.

Repository search, scoped first to the known mining subtree and then widened:

```sh
rg -n -i 'Euclid.?Mullin|Mullin|irreducible pair|multiple triples|2813785|115908845|635825190|A000946' Proofs -g '*.lean' -g '*.md' -g '*.json' --max-count 8
rg -n -i 'euclid|prime.*generat|prime.*prod.*\+ 1|\+ 1.*prime.*prod|irreducible.*pair|planar' Proofs/Sorry Proofs/Erdos Proofs/Enumerative -g '*.lean' --max-count 3
```

The all-Proofs alias/constants screen found only the accepted round-1 number-theory
artifacts. The expanded semantic screen produced 131 displayed matches, inspected in
context: overwhelmingly Euclidean geometry/planar diameter and Euclid infinitude arguments,
not ordinary-prime path generation. Nearby `PlanarDiameterGraph` concerns finite distance
graphs, not this arithmetic graph. A prime/API candidate list had 209 files; **we did not
claim to read all 209 in full**. The round-1 documented least-factor/product semantic
screen is reused, not falsely rerun or promoted to an exhaustive equivalence proof.
The new arithmetic graph, tuple-loop, and growth claims were absent from the inspected
screens except for semantic relationships explicitly retained above. This is bounded
repository novelty evidence, not a decidable global semantic-duplication theorem.

## Round-3 frontier (not selected this round)

1. **Kernel bridges:** prove all legal paths are distinct prime tuples, tuple endpoint
   uniqueness determines length, and the CRT converse identifies shared-root legal paths
   with congruence equivalence. Prove completeness of the finite tuple-count cutoffs
   before using the asymptotic counts as reusable proof infrastructure.
2. **Source-cited arithmetic support:** arXiv:1511.00601, Booker–Browning, *Square-free
   values of reducible polynomials*, is an explicit reference at lines 1694–1697 and
   source of Lemma 2.14's bounds. Fetch directly only if selected in a later bounded
   round, inventory the complete version, and distinguish proved support from conjectures.
3. **Historical heuristics:** Shanks, *Euclid's primes*, Bull. Inst. Combin. Appl. 1
   (1991), 33–36, is cited for the random-residue reasoning. A primary read could clarify
   seed/path conventions, but the present graph paper does not settle C2.
4. **Planarity:** give a precise formal research interface for the modulo-6 side question
   and decide whether any source actually conjectures a polarity. Do not admit either
   polarity merely because the interrogative is precise.
5. **Finite certificates:** reproduce small graph levels/known small multiple triples
   by exact arithmetic and compare source tables; large level-21 collision prime
   certificates are a separate project. Finite experiments cannot prove an infinitude
   or asymptotic claim.
