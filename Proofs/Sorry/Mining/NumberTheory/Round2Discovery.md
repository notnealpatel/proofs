# Round 2 — bounded discovery evidence

## Selection and constraints

The accepted Round-1 manifest at base `eed2b273e2c9c9dce77e70481b1387e4d62d192a` identifies `arXiv:1508.03039` as the first actionable citation frontier. Round 2 follows that recorded edge rather than restarting topical search. The new selected primary paper is Booker–Irvine, *The Euclid–Mullin graph*, pinned to arXiv:1508.03039v2. No second new primary paper is selected or fetched this round. Round-1 artifacts and their five admitted claims remain unchanged.

## Bounded OpenAlex graph

Two calls were made using the already-known graph work ID `W1872981680`: `references` and `citers`. No redundant metadata lookup was required to retrieve the known arXiv source. Both calls canonicalized to the same ID and identified DOI `10.1016/j.jnt.2016.01.013`; the seed abstract is **missing**. The provider exposes submitted/published alternate locations and several Bristol repository records, but these metadata versions were not compared to the pinned primary TeX. Metadata does not establish any mathematical claim.

`references(W1872981680)` reports nine indexed references (advisory) and returns the first five valid distinct indexed works, **truncated**, in provider order:

| ID | Provider title | Direct locator retained | Evidence limitation |
|---|---|---|---|
| W749598 | Binary Quadratic Forms | DOI 10.1007/978-3-540-46368-9_2 | Abstract missing; provider matching not independently certified |
| W1957706127 | Square-free values of reducible polynomials | arXiv:1511.00601, including v3 alternate; DOI 10.19086/da.732 | Complete provider abstract; no new full-text inspection |
| W1973292423 | Euclid Prime Sequences over Unique Factorization Domains | DOI 10.1080/10586458.2008.10129035; http://projecteuclid.org/euclid.em/1227118967 | Complete provider abstract; no new full-text inspection |
| W2050171281 | On Mullin's Second Sequence of Primes | arXiv:1107.3318, including v2 alternate; DOI 10.1515/integers-2012-0034 | Complete provider abstract; no new full-text inspection |
| W2065456851 | On the Distribution of Additive Number-Theoretic Functions | DOI 10.1112/jlms/s1-30.1.43 | Abstract missing; provider matching not independently certified |

`citers(W1872981680)` reports two citing works and returns both, newest publication date first (ties provider-defined):

1. `W1957706127`, *Square-free values of reducible polynomials* (arXiv:1511.00601; DOI 10.19086/da.732).
2. `W2412425634`, *A variant of the Euclid–Mullin sequence containing every prime* (arXiv:1605.08929), the already inspected Round-1 source.

The second edge closes the evidenced citation cycle from the selected graph paper to the accepted source neighborhood. Two returned results do **not** prove that only two citing works exist. The reducible-polynomial paper occurs as both a reference and a citer in provider metadata; relation directions are retained as returned, not silently reconciled into one direction. Its primary bibliography would have to be checked before using that apparent reciprocal relationship historically. Abstracts, dates, title similarity, and indexed citation relations are leads rather than theorem evidence.

## Retrieval provenance

The references tool's full provider response was retained during the session at `/tmp/yah/spill/01a17150-ed55-71aa-ab8a-e84987b5d2e7/openalex-IcswmoN.txt`. This scratch path is not a promised persistent artifact; the bounded IDs, directions, retrieval locators, missing-abstract states, truncation, and limitations needed for continuation are preserved above and in the cumulative manifest. Citer metadata was returned directly in the session. Primary mathematical inventory, source hash and clause mapping are retained in `GraphSourceAudit.md` and `GraphLeanAudit.md`, not inferred from OpenAlex.

## Continuation policy

Round 3 should start from the updated cumulative frontier. Direct known locators remain actionable even when abstracts are missing. Choose a single next paper based on an explicit unresolved object/claim edge; do not treat metadata as an obligation to traverse the whole neighborhood. The C2 distinction between existence of one covering infinite path and union-of-all-paths graph coverage must remain explicit.
