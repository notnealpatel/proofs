# Conjecture-mining ledger

For the bounded campaign's current accounting, verification, and continuation
points, see [ClosureSnapshot.md](ClosureSnapshot.md). Historical round logs
remain snapshots rather than current global totals.

This directory is an **iterative research ledger**, not a permanent service.  Each
team manifest is its cumulative current-team state: when a new bounded batch is
added, increment its positive-integer `round` and retain prior claims and
frontier history rather than replacing them.  The standard-library CLI in
`Programs/ConjectureMining/ledger.py` discovers these fixed locations:

- `Proofs/Sorry/Mining/NumberTheory/manifest.json`
- `Proofs/Sorry/Mining/Enumerative/manifest.json`
- `Proofs/Sorry/Mining/Graphs/manifest.json`

A missing team manifest is informational, so validation and an empty or partial
merge can be used while teams work independently.  The tool does no network
access, scheduling, or background work.

## Exact usage

Run from the repository root:

```sh
python3 Programs/ConjectureMining/ledger.py --repo . validate
python3 Programs/ConjectureMining/ledger.py --repo . validate --json
python3 Programs/ConjectureMining/ledger.py --repo . merge --output /tmp/mining-frontier.json
# Omitting --output writes the merged JSON document to stdout:
python3 Programs/ConjectureMining/ledger.py --repo . merge
```

Validation prints the number of present manifests, counts for every claim
status, and sorted diagnostics.  It exits 1 when an error is present and 0 when
there are only warnings/information.  `merge` refuses to emit a document when
validation has errors.  Its deterministic combined document contains status
counts, the ongoing frontier, declared hyperedges, and seed, paper, and
paper-local claim nodes.  Every occurrence and its originating manifest is
retained; conflicting records are not silently overwritten.  Declared edge
node lists and their direction/order are preserved as written rather than
having sources or endpoints invented.

Run the isolated tests with:

```sh
python3 -m unittest Programs/ConjectureMining/test_ledger.py
```

## What validation means

The CLI checks the documented JSON shape, exact list and boolean types,
nonempty mandatory strings, enums, required formalization fields, identity
collisions, and filesystem references.  Unknown object fields are errors, as
are duplicate JSON object keys and non-standard JSON constants.  `round` must
be a positive integer (JSON booleans are not integers for this purpose), and
each manifest's `team` must agree with its directory.

Lean paths must be POSIX-style repository-relative `.lean` paths beneath
`Proofs/`.  Lexical traversal and absolute paths are rejected.  The resolved
path must be a regular file contained in the repository's resolved `Proofs/`
directory, which also rejects symlink escapes.

For a referenced declaration, the CLI removes strings, line comments, and
nested block comments, tracks common `namespace`, `section`, and `end` forms,
and searches common declaration commands for an exact qualified name.  This is
only a conservative text-based existence check.  It is **not Lean parsing or
elaboration**, does not inspect the declaration's type or proof body, and can
miss generated declarations, quoted identifiers, attributes or unusual syntax.
A successful check does not establish that a file compiles, that a declaration
has no `sorry`, or that it proves the prose claim.  Conversely, failure may
mean the source uses unsupported syntax.  Team `checks` are recorded command
and result strings; recording them is not evidence that this CLI executed them.

Schema validity likewise does not establish fidelity to a source, novelty,
truth, refutation, or mathematical correctness.

## Status meanings

- `formalized_sorry`: a Lean declaration is linked, but it is intentionally
  incomplete or sorry-backed; this is not a proof.
- `proved`: the team reports a completed formal artifact.  The ledger only
  checks that the path and textual declaration reference exist; independent
  Lean execution and review are still required.
- `refuted`: the team records evidence that the stated claim is false.  A Lean
  artifact is optional and the source/counterexample still needs review.
- `blocked`: formalization or source work has a recorded obstacle; a Lean
  artifact is optional.
- `duplicate`: the claim is reported as already represented elsewhere; notes
  should identify the other record.  A Lean artifact is optional.

Claim labels are paper-local: the identity is `(paper id, claim id)`.  Reusing
“Problem 1” in different papers is not a collision.  Repeated OEIS, paper, or
paper-local claim identities are always diagnosed.  Identical shared records
are informational and differing shared records are warnings; legitimate teams
may inspect the same seed or paper.  The merge retains all versions so a future
round can reconcile them.

## Research and iteration requirements

Each paper entry should point to a primary source and explain why it was
selected.  Each seed's `novelty_evidence` should say what was actually searched
and compared.  Neither prose nor a database query warrants an unqualified
novelty claim: record search bounds, uncertainty, and unresolved conflicts.

`inventory_complete: true` means the team inspected the **selected paper** and
recorded all in-scope conjectures, questions, and problems it found.  It does
not mean that the literature was exhaustively searched.  In particular,
OpenAlex references/citers or other neighboring records are nonexhaustive
discovery aids, not a completeness certificate; primary texts must be checked.
Use `false` when selected-paper inspection is unfinished or access is partial,
and explain the remaining work through notes/frontier entries.

A new batch should therefore increment the team's `round`, retain the prior
cumulative records and frontier history, and then:

1. choose seeds and papers with explicit reasons and primary-source URLs;
2. inventory each selected paper, preserving source labels and locations;
3. record faithful prose, status, uncertainty, and any Lean provenance;
4. record declared relationships with evidence and keep unresolved endpoints
   visible rather than inventing sources;
5. run validation and, separately, any relevant Lean commands;
6. append actionable frontier items (`reason` plus `next_action`) for citations,
   source access, reconciliation, or formalization work still open; and
7. carry that cumulative frontier into later bounded rounds rather than
   deleting history or declaring the overall discovery process complete.

This workflow catalogs and formalizes research claims.  It must not be
represented as automatically proving open problems.
