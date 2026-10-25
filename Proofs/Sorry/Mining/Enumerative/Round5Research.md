# ROUND5 research: the accepted A211480 frontier

## Scope, source and selection

This round starts at accepted `Round4OEIS.md` and manifest action
`R5-OEIS-A211480`, not an unrelated search. The sole selected primary is the
**OEIS canonical entry A211480**, internal revision **#44, Jun 10 2023
08:09:08**, `https://oeis.org/A211480/internal`. It is **not a paper**.
`A211480Canonical.html` retains the complete actual previously fetched HTML,
12,675 bytes, SHA256
`72d32c18a8ab2af371841ada195f46f61648ca098643e9a257938e389c04e11f`.
The download path and earlier retrieval evidence remain in `Round4OEIS.md`.
The page footer's later website-wide modification date is not the entry
revision. No re-fetch with a possibly different version was substituted.

The parent read every actual `%I,%S,%T,%U,%N,%C,%H,%F,%p,%t,%Y,%K,%O,%A,%E`
field, not just a search snippet or the one selected comment. The full source
inventory and independent exact computations are in `A211480Inventory.md`
and `A211480Experiments.{py,md}`. Every explicit conjectural formula is
retained, including false ones. In particular, the Barker generating function
and Etienne's **two joined expressions**, not only its final floor expression,
are included. Corrected offset `%O 0,2` and Israel's June 9, 2023 correction
are authoritative for this snapshot; they are not silently undone to make
older formulas work.

The strict ledger schema calls all primary containers `papers` and has no
`source_type` extension field. This round uses an explicitly OEIS-qualified
source ID/title and a selection reason identifying the container as a
canonical sequence entry, not an invented paper. The four accepted paper
records remain unchanged. There is no new scholarly paper this round.

## Source-to-definition contract

For **every `n : Nat`, including zero**, the `%N` count is a finite set of
ordered **signed integer** triples. Each coordinate belongs to the inclusive
integer interval `[-n,n]`; the equation is `w + 2*x + 3*y = 1`. Coordinates
are labeled by their coefficients; no sorting, sign quotient or permutation
quotient is allowed. The right side of Beck's March 23, 2023 `%C` conjecture
is the actual type `Nat.Partition (4*n+2)` restricted to
`Multiset.card p.parts = 3`. `Nat.Partition` already enforces positive parts
and the required total. Multiset equality removes part order but preserves
multiplicity. This is neither an arbitrary sequence parameter, a recurrence
masquerading as the count, a composition class, nor an at-most-three class.
At zero both finite classes are empty: no zero-box solution and no positive
three-part partition of 2.

`A211480Claims.lean` exposes both finite classes and their cardinalities.
The signed tuple convention, inclusive bounds, actual partition object and
all-natural theorem quantifier are documented in that module. The repository's
`PartitionConjugation.card_card_parts_eq_eq_card_sup_parts_eq` is the existing
exact-count infrastructure; its equivalence is used explicitly rather than
creating parallel partition objects. It exchanges exactly three parts with
largest part exactly three, including the empty convention correctly.

The reader-proposed corrected expression `(2*n+1)^2 / 3` is a **proof route**,
not a quotation of a source conjecture and not a definition of either count.
The printed expression `floor((2*n-1)^2/3)` is retained separately using an
integer subtraction/square; natural truncated subtraction is not substituted.
The literal all-natural formula fails at `n=1`, where the actual count is 3
and its asserted value is 0. Its refutation does not refute Beck's equality.

## Scoped semantic deduplication and reuse

The accepted Round4 identifier and mathematical dedup evidence is retained.
A fresh scoped file-type search in `Proofs/Enumerative`,
`Proofs/Sorry/Enumerative`, the local cumulative mining subtree and `Palomar`
covered `A211480`, `4*n+2`, exactly-three/three-positive-parts phrases and the
signed linear equation. The only A211480 occurrences were the accepted
Round4 discovery/evidence/frontier, not an existing Lean equality.
`PartitionConjugation.lean` provides the genuine generic exact-part count
bijection, not this signed-box equality. `A133212SumBinomial.lean`'s `4*N+2`
is a binomial index; `PreTwoEqualsOneCharacterization.lean`'s three positive
parts concern elementary symmetric products, not a sum `4*n+2` or this
linear Diophantine box. They are not semantic duplicates. This is bounded
repository evidence, not exhaustive theorem equivalence or literature novelty.
No accepted mathematical artifact is rewritten.

## Bounded metadata and primary-link discovery

`A211480Discovery.json` preserves the two actual OpenAlex search queries,
returned work identities, typed retrieval locators, abstract states and
selection outcomes. Exact `A211480` returned a biomedical fulltext/identifier
collision (`W1977951440`, DOI `10.1038/eye.1999.46`), with missing abstract;
it is not a mathematical source or an edge. One materially different query,
`"ordered triples" "partitions" "three"`, returned only the first five of an
advisory 1,601 matches (truncated). All five titles and four complete abstracts
were inspected: statistical set partitions, information partitions,
Littlewood–Richardson hives, fuzzy hypergraphs and a malformed language
abstract. None evidences this conjecture. No papers were fetched, selected,
or treated as inspected from this metadata. No bounded search establishes
absence, novelty or resolution.

Direct inspection of the complete canonical entry shows one b-file link
(`A211480/b211480.txt`) and related-sequence links A211422, A014642, A005449,
A016754. It contains **no direct short paper essential to the conjecture**.
Those links are retained as source-local edges in the discovery record but
were not followed into another source. There is no invented scholarly
citation graph for an OEIS-only record and no additional paper inventory
obligation has been triggered. This is complete selected-entry inspection,
not complete traversal of the literature or all linked OEIS records.

## Workflow and evidence distinctions

One mathematical investigator exclusively settled the candidate proof design
before a proof writer was allowed to expand universal machinery. A separate
narrow writer built the exact object definitions and structural target in
parallel. A third owner read the original source and performed independent
exact experiments. Final independent review compares the original canonical
entry directly to the final types/definitions and inventory, not merely a
writer's summary. At most four descendants are active.

`leandoc` and `sagedoc` are installed. `leandoc --help` is treated as an
exact-name miss, not a help switch. Focused concept searches followed by
exact-name API lookup and actual Lean probes settle representation details.
Sage is selected by explicit `SAGEDOC_PYTHON=/opt/sage-10.9/bin/python`, not
by guessing from PATH. Actual commands, failures/fixes and bounded arithmetic
ranges are retained in the definition/experiment and final review records.
Normal Lake elaboration with `autoImplicit=false`, transitive axiom audits,
finite calculations, source-fidelity review and ledger/schema validation are
distinct evidence layers. A statement with `sorryAx` is never reported proved.

The actual final integration is recorded in `Round5Review.md`; it supersedes
interim temporary-dependency checks without erasing them. `A211480Lattice.lean`
proves the actual finite coin recurrence and full residue formula;
`A211480Support.lean` proves the actual-partition/conjugation/multiplicity bridge;
`A211480Signed.lean` proves both bad-region cardinalities and their disjointness.
`A211480Checks.lean` proves the source equality at zero without invoking the
universal admitted theorem. The settled universal argument and precise map
obligations are retained in `A211480ProofRoute.md`.

**The universal source theorem is still admitted.** Its unpaid Lean bridge is
the signed-to-bounded-nonnegative translation plus exhaustive decomposition,
then residue arithmetic/cancellation. Proven supports do not discharge that
admission by import. All six normal targets (five object/support modules and
`Round5Checks`) build against the actual integrated dependencies. The complete
transitive audit covers 36 public declarations: 27 theorems/lemmas (26 independent
of admissions) and 9 definitions. Only the main conjecture has `sorryAx`.

The retained Sage rerun uses `/opt/sage-10.9/bin/python`, reports Sage 10.9, and
checks all `n=0..100`, 47 canonical terms, and legal recurrence indices `5..100`.
Its exact marker is `PASS_WITH_LITERAL_SOURCE_COUNTEREXAMPLES`, not a generic
proof-success marker. The literal GF and both Etienne expressions fail at one;
the structural conjecture has no tested mismatch. Independent review found no
source-to-code defect and independently reran the retained Sage experiment.
Final ledger/schema/merge and preservation outcomes are in `Round5Review.md`
and the retained closure logs. No further round or trunk adoption is performed.
