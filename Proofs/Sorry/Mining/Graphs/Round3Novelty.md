# Round 3: bounded novelty and provenance audit

## Scope and result

At accepted base `38525c193b5a93778dde2b5f6411eeb44d1bdb8b`, searched `Proofs/` and `Palomar/` source text, not every possible mathematical equivalence or imported mathlib theorem. Exact command patterns and actual hits are retained in `round3-dedup-search.log` and `round3-equivalence-search.log`. The first log includes the newly written source inventory and OpenAlex evidence; these are identified as this round's notes, not pre-existing statements. No new OEIS identifier was introduced. Existing A297557 and A053307 remain cumulative seeds, not purported identifiers for the ideal-generation conjecture.

The name/ID search included `ideal.generation.conjecture`, `cohen.macaulay.type`, Geramita, Orecchia, CHVT DOI, GGR1986 DOI suffix, `generic.s.position`, and the paper title. Accepted graph notes name IGC without stating it. No prior IGC or CMT formal theorem was found. A second Lean-only semantic search used `generic.*point`, `point.*generic`, `socle`, `homogeneousSubmodule`, `hilbert.function`, `hilbertFunction`, and `minimal.*generat`.

Inspected substantive near hits:

* `Proofs/Sorry/BilinearComplexity/BorderApolaritySlip.lean`, first95 lines: documentation-only border-apolarity archive; explicitly no Hilbert-scheme or point-ideal formal statements. It discusses generic multigraded Hilbert functions of points, but not multiplication ranks for ideals of generic projective points.
* `Proofs/Sorry/AlgComplexity/Vp2/Apolarity.lean`, first80 lines: tensor border-apolarity modeled finite linear algebra, min-truncated dimensions, not ordinary homogeneous ideals of projective points or their generator/type conjectures.
* `Proofs/Combinatorics/SallyThreeGeneratedHilbert.lean`, first75 lines: numerical-semigroup representation-length Hilbert function, not generic point ideals.
* `Proofs/Analysis/LogConcaveConvolutionPreserved.lean`, first50 lines: coefficient convolution theorem; explicitly not a Hilbert-function formalization.
* `Proofs/Sorry/ShearEC/ShearQuadraticRank.lean`, around180–198: uses mathlib homogeneous polynomial submodules as linear algebra support; no point evaluation or source rank conjectures.
* Numerous `minimalGenerators` hits in numerical-semigroup files concern additive generators, not polynomial-ideal generators. Generic independent-set infrastructure is not an equivalent reformulation of IGC or CMT: graph invariants certify particular monomial lift constructions only, and the source explicitly says the conjectures can hold beyond those construction ranges.

Thus the two generic rank conjectures and historically conjectured equality-threshold formulas are new **within the inspected repository scope**, not new mathematics. The 0D paragraphs define satisfaction properties of a given ideal; they are not promoted to new universal assertions. Two qualitative gaps are retained without invented formulas. The named-only BV historical entry is retained as a source-local blocked item, with a note pointing to the newly recovered primary statement; its old source did not suddenly acquire that statement.

## Actual bounded OpenAlex neighborhood

`round3-openalex.json` retains the references response verbatim, including provider records/locations/abstract states, plus clearly labeled compact transcriptions of three other actual tool calls.

1. Lookup DOI10.1081/agb-100107953 resolves W2003036858 (2001); complete abstract, closed publisher record and CiteSeerX alternate raw author source. Abstract metadata was **not** used to infer claims.
2. One lexical search `Computing spreading covering numbers`, limit5, returned W2003036858, W2963962749, W1495488601, W7213599420, W2067092314. Advisory count141291 is broad provider matching, not topical coverage. Last two hits were neither selected nor read. No second equivalent search was issued.
3. References: first5 valid distinct IDs in provider order from6 indexed references; all5 resolved, truncated=true. W1515761639 (*Combinatorics and Commutative Algebra*, DOI10.1007/b139094, complete abstract), W2027742133 (*Generating monomials in dimensions three and four*, DOI10.1016/s0022-4049(97)00215-6, missing abstract), W2041242728 (*Computation of Hilbert-Poincaré series*, DOI10.1016/s0022-4049(96)00035-7, missing abstract), W2052636077 (*Computation of Hilbert functions*, DOI10.1016/0747-7171(92)90024-x, missing abstract), W2053808198 (GGR1986, DOI10.1016/0022-4049(86)90029-0, missing abstract). These are indexed `CHVT cites neighbor` edges only because CHVT full text was inaccessible. The sixth indexed reference was not expanded.
4. Citers: newest-first, limit5, advisory count3, returned Machacek2021 W3094248273, BV published2013 W2963962749, BV preprint2011 W1495488601. The latter two are a preprint/published pair, not two distinct mathematical sources. This closes the accepted citation neighborhood; it does not prove no other citers exist.

The fallback edge is deliberately precise: BV primary bibliography cites **GGR1986**; CHVT indexed references also return that work. The selected canonical journal-hosted **GGR1984** announcement has the same authors/title and explicitly announces results whose full proofs will appear elsewhere. It is a related primary announcement, NOT the document identified by the1986 DOI. Neither version identity nor completeness of the later paper's inventory is claimed. See Round3SourceInventory.md for the ten-page coverage, canonical locator and hashes.

## Round 4 bounded actions

Prioritize the later full-proof GGR1986 primary (DOI above) to check differences and source-theorem bridges, or the actual original IGC and CMT statements cited on GGR1984 pp2–4. Do not re-read the1984 announcement as a fresh source. CHVT remains a retrieval frontier with recorded failed exact locators, not a negative mathematical inventory. Modern resolved/open status has not been established for either historical conjecture family.


## Final coverage accounting

The scoped novelty audit identifies recovered source statements, not completed
formalizations: all four precise GGR originals are blocked for full coverage,
and two qualitative items are blocked for lack of a precise assertion. Four
admitted affine-chart specializations remain partial artifacts only. No proved
full-source equivalence theorem is present, so this round claims zero new
completed original-source formalizations. See Round3Review.md.
