# Round 3 — bounded metadata discovery and provenance

## Selection

This round follows the retained `arXiv:1107.3318v2` frontier in the accepted
Round-2 ledger, not a new topical search. The one newly selected primary paper is
Andrew R. Booker, *On Mullin's Second Sequence of Primes*, arXiv:1107.3318v2,
OpenAlex `W2050171281`, DOI `10.1515/integers-2012-0034`. Its primary-text inventory,
version, hash, semantic deduplication and actual new declarations are recorded in
`MullinSecondSourceAudit.md` and the cumulative manifest. This metadata record does
not establish any mathematical claim.

## Bounded OpenAlex graph

Exactly two calls were made for the known work ID: `references(W2050171281)` and
`citers(W2050171281)`. Requested and canonical IDs agree. The seed abstract is
provider-labeled complete. Alternate locations include the unversioned arXiv,
the explicit v2 locator, a Bristol publication record, the publisher DOI, and
Zenodo records `10.5281/zenodo.10144161` / `10.5281/zenodo.10144162`. These alternate
versions/licenses were not compared and are not silently substituted for v2.

`references` returns both indexed works, in provider reference order, with limit5
and `truncated=false`. The advisory indexed count is2; it is **not** a complete
bibliography inventory.

| Work | Stable locator | Abstract / retrieval status |
|---|---|---|
| `W586135738`, Iwaniec–Kowalski, *Analytic Number Theory* | DOI `10.1090/coll/053`; alternate `https://people.math.ethz.ch/~kowalski/ik-ant-exp-sums.pdf` | Provider labels abstract complete, but its visible ending is cut at “The exercis”; do not treat it as the complete book abstract. Canonical DOI fetch attempted and returned HTTP403. Identity/content not independently verified from that blocked publisher page. No full book read. |
| `W2005936791`, Crandall–Pomerance, *Prime Numbers: A Computational Perspective* | DOI `10.1007/0-387-28979-8` | Abstract missing. Canonical DOI fetch succeeded HTTP200, 271312-byte HTML; page title is “Prime Numbers: A Computational Perspective | Springer Nature Link”. This verifies the title/locator, not its mathematical contents or provider date/type. No full book read. |

The second provider record has bibliographic noise (type article, questionable
primary repository/journal assignment). We preserve the DOI/title handoff rather
than endorsing those fields. The first DOI failure is a retrieval limitation, not
evidence that the book or reference does not exist.

`citers` returns one indexed citing work, `W1872981680`, *The Euclid–Mullin graph*,
DOI `10.1016/j.jnt.2016.01.013`, arXiv:1508.03039. Its abstract is missing.
Ordering is publication-date descending, ties provider-defined. The advisory count1
and one returned row do not prove there is only one citer. This closes the
already-evidenced graph-paper reference edge: the graph primary source was fully
inspected in Round2, and its bibliography/ledger identify this paper. No new full
primary paper is selected from these neighbors this round.

## Evidence retention and limits

Tool responses were read in-session. The successful publisher fetch was saved at
`/tmp/yah/dl/01a17150-ed55-71aa-ab8a-e84987b5d2e7/fetch-1792908599004-84527b3.html`;
that scratch path is not promised durable storage. All identifiers, relation
directions, locator checks, missing/malformed abstract states and retrieval limits
needed to continue are retained here and in the manifest. Citation APIs are partial
leads; canonical landing-page verification is not full primary-text inspection.
The complete selected-primary-source inventory is a separate evidence layer.

## Continuation policy

Do not start another round or expand to another paper to inflate a negative or
duplicate inventory. Reuse accepted path objects/support and keep C2's finite-seed
ambiguity explicit. Round4 should choose one specific remaining proof bridge or a
previously evidenced unread paper only after reviewing Round3Outcome.md and the
cumulative frontier. The books above are background leads, not automatically
recommended full-source mining targets.
