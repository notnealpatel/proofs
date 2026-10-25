# Round 4 independent source-to-Lean review

## Design gate

The initial mathematical design was independently approved before writer
implementation; `Round4Design.md` records the representation contract and source
scope. That approval was not permission to count a later incomplete
implementation as a full source formalization.

## First actual-code review: recovery withheld

Independent reviewer `projective-final-review` inspected exact writer output
`9f2c8705c5d1e288ff524de1e0edf6c848c99646` read-only against the retained
1984 ten-page primary text (especially p2 and pp3–4), the old definitions and
actual new module. It ran the exact-file audit successfully, retaining its
independent output in `/tmp/ggr1984-independent-final-audit.log`.

**Neither recovery was authorized at this stage.** The reviewer found the
arbitrary-field projective representation and finite-field workaround sound,
but identified two high-severity source-coverage gaps:

1. `generatorCount` counts the actual degree-d kernel plus the actual
   degree-(d+1) shadow quotient, not by definition all minimal generators.
   A genuine total minimal-generator space and an explicit threshold
   identification/generation statement were missing.
2. `projectiveType` counts actual normalized reduction subquotients over K(T),
   but the equality with the original coordinate ring's source type over K
   was only prose. A genuine original invariant (e.g. last Koszul homology)
   and explicit field-extension/coordinate/regular-reduction bridge statements
   were missing.

These were missing consequential statements, not mathematical counterexamples.
The reviewer explicitly approved original-field all-degree GP, arbitrary-field
nonzero nonproportional projective representatives, nonzero polynomial
hyperplane, invertible coordinates, proportionality descent and scaling
independence. It checked d=1 and n=1, finite-dimensionality of all existing
pieces, and Nat predecessor bounds. It also noted that the all-degree
`threshold_reduction_shape` already excludes ALL lower socle contributions;
there is no remaining missing concentration clause in that statement.

Admitted proofs of correctly stated invariant bridges are permitted; omitted
bridges in prose alone did not satisfy the recovery gate. Both claims remain
blocked until a corrective design and exact final-code review authorize them.
No manifest transition was made on the basis of the first review.

## Corrective design and exact-final-code gate: both recoveries authorized

After the rejection above, the same independent reviewer approved the bounded
actual-invariant design **before** corrective writer work (design output
`17ce426a3b6a7a57f4a1d20b6a18454fc1e3590a`). The contract and chronology are in
`Round4Design.md`; design approval did not itself change source status.

The reviewer then inspected exact finalized corrective output
`ea0921f2fc5fc11cc1d46dfa9ae31fec0572d656`, not its retained stale first-draft
workspace. Its final read-only review output is
`0e4169d0a3b8a730b5836d8561cba9202048b290`.
The integrated Lean SHA256 is
`c798fbcf15f9456691683dbe2c26e8ece01f78958c457042585072be91986f20`.

**Both transitions `blocked → formalized_sorry` are explicitly authorized:**

| Original source claim | Actual final declaration | Final correspondence |
|---|---|---|
| GGR84-HIST-THRESHOLD-GENERATORS | `GGR1984.Projective.threshold_generator_count` | Total minimal homogeneous generator number of the ORIGINAL projective ideal |
| GGR84-HIST-THRESHOLD-TYPE | `GGR1984.Projective.threshold_cohen_macaulay_type` | Dimension over ORIGINAL K of the actual last Koszul homology, hence the source CM type |

The generator review checked the actual intersection of kernels to `K[z]`,
`X_i ↦ a_ji z`, multiplication on **all** ideal elements, and the quotient
`I/(Σ_i X_i I)`. The sum equals `R₊I`, since any positive-degree multiplier
factors through a variable. Explicit finiteness is required before taking
finrank. The ideal-piece correspondence, vanishing at **every** degree through
`d`, generation by actual homogeneous degree-`d+1` elements, and comparison with
the two-degree count are all genuine structural statements. None assumes the
requested binomial value. Their proofs remain explicit admissions.

The type review checked that the final terms with `r=n+1` variables,
`A → A^r → A^{i<j}`, compute `H_(r−1)=H_n`, not `H_(n+1)`.
The differential is `x_i b_j − x_j b_i`; its composite is proved zero and its
first map is corestricted into the actual second kernel before quotienting.
This is correct for `n=1` and characteristic two. Finiteness is explicit. For
a dimension-one CM point ring, this homology dimension is the last total Betti
rank/source type. The admitted sourceType/projectiveType bridge names the
flat-extension, coordinate, regular-reduction and **full** socle comparison.
The previously reviewed all-degree socle concentration excludes missing
contributions.

The reviewer confirmed arbitrary fields/characteristics; all nonzero,
pairwise nonproportional projective representatives; original all-degree generic
s-position; `n≥1`, `s>n`, least cutoff and equality; `d=1` and `n=1`; and the
finite-field no-original-chart cases. No arbitrary rank predicate or answer is
hidden in a definition. Its sole nonblocking stale-description finding concerned
the earlier `Round4Lean.md` conclusion paragraph; parent integration corrected
it to `totalGeneratorNumber`/`sourceType` and made the explicit `letI` finiteness
requirements clear. No Lean source change followed final review.

## Final integrated evidence and proof boundary

Parent reran the exact auditor and both canonical Lake targets successfully:

* `python3 Proofs/Sorry/Mining/Graphs/audit_round4_axioms.py`
  → `round4-lean-check.log`, PASS under `-DautoImplicit=false`.
* `lake build Sorry.Mining.Graphs.GGR1984 Sorry.Mining.Graphs.GGR1984Projective`
  → `round4-lake-projective.log`, PASS, 8696 jobs.
* Both old auditors → `round4-round3-lean-check.log` and
  `round4-accepted-lean-check.log`, PASS.

Exact new trust ledger: **39 theorems =24 clean support +10 local admitted
structural/finiteness bridges +3 derived admission-dependent numerical lemmas
+2 admission-dependent source assertions**. All **32 new objects** are
`sorryAx`-free. The 56 old GGR declarations/projections remain audited, with
exactly four chart assertions depending on `sorryAx`; the older graph module
still has 28 clean support theorems and five source admissions. No custom axiom
or native-execution enlargement occurs.

This is completed full-domain **statement encoding**, not a kernel proof of
either source result. All named algebraic bridge/finiteness obligations remain
unpaid proofs. Strict generic IGC/CMT and both qualitative GGR items stay blocked.
The original round3 correction and this round's rejected first draft remain
historical evidence; neither is silently rewritten into a success.


Final cumulative schema validation and merge also passed after the round4
record edits: `round4-ledger-validation.json` has diagnostics=[],3 manifests;
`round4-ledger-merge.log` records the successful nonempty
`round4-merged-ledger.json` output. Repository-wide totals are48
formalized_sorry,37 blocked,12 duplicate,1 refuted,0 proved, **not** Graphs
totals. `round4-preservation-check.json` passes the exact38 unchanged accepted
files, two authorized import/audit exceptions, append-only records, both reviewed
recovery transitions and Graphs7/15 accounting. The jj stored-snapshot scope
limitation is recorded alongside the direct current-byte checks.
