# Round 2 outcome and durable continuation frontier

## Completion and scope

This finite round is complete. All identified statement and metadata defects were
reconciled; the remaining admissions, blocked source questions and explicitly unpaid
kernel bridges are research status, not hidden integration fixes. **No source
conjecture was proved.** No additional round was started.

All repository writes are confined to `Proofs/Sorry/Mining/NumberTheory/`. The
accepted Round-1 mathematical/source/audit/experiment artifacts are byte-for-byte
unchanged. The cumulative `manifest.json` retains the original seeds and original
paper, edge, frontier and check records as exact array prefixes. Historical frontier
records are not silently rewritten: Round-2 outcome entries identify which actions
were explored or superseded. No root build files were changed or trunk adoption
performed. Generated `.olean` files were removed after final compilation.

## Exact counts and their meanings

| Evidence layer | Round 1 retained | Round 2 added | Cumulative |
|---|---:|---:|---:|
| Selected primary papers | 1 | 1 | 2 |
| Proved support theorem declarations | 11 | 35 = 22 Chua + 13 graph | **46** |
| Admitted source assertion declarations | 5 | 17 graph | **22** |
| Proved source conjectures | 0 | 0 | **0** |
| Source-inventory rows | 5 | 26 | **31** |

The new paper's 26 rows consist of **17 admitted assertions, 3 duplicate/reformulation
rows, and 6 blocked rows**. The cumulative number-theory ledger has **22
`formalized_sorry`, 3 `duplicate`, 6 `blocked`, 0 `proved`, 0 `refuted`**. Support
proofs are not mislabeled as proved conjectures in that ledger. One admitted G12
theorem preserves both numerical clauses as a conjunction.

The repository-wide CLI sees three mining manifests, including unrelated accepted
batches. Its aggregate counts are **29 formalized_sorry, 21 blocked, 3 duplicate,
0 proved, 1 refuted**; these are not the counts of this number-theory batch.

## Mathematical changes and reuse

### Actual Chua recurrence: 22 completed support proofs

`ChuaSupport.lean` imports the accepted `EuclidMullin.lean`, introducing no parallel
sequence, admitted definition, new axiom or source-conjecture hypothesis. It proves:

- Prefix squarefreeness, freshness and injectivity from the actual divisor-product
  recurrence, including the genuine initial state `1` and initial prime `2`.
- Positive divisors correspond uniquely to subsets of earlier **indices**; empty
  and full subsets and the unit/full divisors are included.
- The complementary product equals the exact natural quotient.
- The **entire** divisor factor product equals the product over all index subsets,
  retaining multiplicities when complementary subsets yield the same sum.
- The next prime is available for some subset and no greater than any prime
  available from any subset: global leastness, not a prechosen-subset surrogate.

All 22 declarations transitively exclude `sorryAx`. Exact signatures, proof argument,
API discovery, commands and limitations are in `ChuaSupportAudit.md`; compiler API
probes are in `ChuaProbe.lean` / `ChuaProbe.log`.

### Euclid–Mullin graph: one new primary source

Selected from the accepted citation/shared-object frontier:
**Booker–Irvine, The Euclid–Mullin graph, arXiv:1508.03039v2, 6 March 2016**.
The writer and independent reviewer each read the complete available 1,758-line
primary TeX, including proofs, tables, side clauses and bibliography. SHA256:

`26419bfa6c19b964e1bf4f8f13e68121734d0708fdd63d603d482e201da25861`

External figure pixels were unavailable; their captions and text were read. No
journal/v1 comparison or current-literature status survey is claimed. Bounded
OpenAlex metadata traversal and its truncation/provenance are recorded separately
in `Round2Discovery.md`; no second new primary paper was selected.

`GraphClaims.lean` uses genuine prime-divisor paths, positive roots, actual endpoint
products, distinct-node levels, the largest-prime-factor branch, prime tuples,
irreducible pairs and actual finite counts. It imports and connects the accepted
ordinary orbit instead of redefining it. Its 13 support proofs include the exact
path/level membership bridge, ordinary-orbit membership, safe largest-factor branch
membership/positivity, positive level counts and the literal 18-modulus/42-progression
table sizes. All 13 transitively exclude `sorryAx`.

The 17 source admissions include graph-edge prime coverage, unique paths below
level21, multiple triples and their precise asymptotic, reachable loops, largest-factor
unit equidistribution, all42 progressions, both finite level-count expectations,
separate level-growth assertions, distinct chain notions, and distinct-modulus versus
pair-count assertions. See the complete source-to-type map in `GraphLeanAudit.md`.

## Independent review and reconciled findings

`GraphSemanticReview.md` preserves the independent review and explicitly separates
its review-time metadata findings from the parent's later reconciliation.

1. **Seed/edge scope:** a covering path from finite seed P gives edge coverage in
   the seed-product graph only for primes outside P. Seed primes divide every
   reachable node and cannot label subsequent edges. All-prime edge coverage from
   such a path follows only for an empty seed; the seed-product need not itself be
   reachable from1. The audits were corrected. Original C2 remains unchanged and
   no empty-seed or universal-seed strengthening was invented.
2. **Precise G12 expectations:** missing certified source data block a proof, not
   an admitted statement. The source-reported known totals3357759/807458 plus
   expected unseen bounds1000000/50000 yield total-level bounds4357759/857458,
   on levels0..17/0..16 respectively. Both are now one reviewed conjunction.
   Qualitative “fewer still” / unlikely-lower-loop prose remains G12q, not a
   manufactured numerical bound or probability.
3. **Metadata:** all new-paper summaries now say26/17. G12 links to its actual
   Lean file/declaration and has a `formalizes` edge; blocked G12q uses null/null.
   The historical writer compile remains honestly16-admission evidence, separate
   from the final17-admission compile. Both the cumulative manifest and supplementary
   `GraphLedgerAdditions.json` agree on the final paper inventory.
4. A provenance-prefix check caught an earlier overbroad replacement of the retained
   Round-1 Sage count168 with178. The original check was restored literally and
   prefix hashes now guard every original ledger array.

No reviewed mathematics changed during the final metadata reconciliation. Final
`GraphClaims.lean` SHA256 remains:

`baec93dc5d5bf9154f8db40bbcd3fa7e918c598fb3e453a320b5ebbf8d283975`

## Executed verification, failures and limits

### Lean elaboration and transitive axioms — final exit0

Lean4.33.0-rc1; `autoImplicit=false`. Final bounded task
`round2-final-lean-batch` ran the following success-dependent chain (600s limit):

```sh
lake env lean -DautoImplicit=false \
  -o Proofs/Sorry/Mining/NumberTheory/EuclidMullin.olean \
  Proofs/Sorry/Mining/NumberTheory/EuclidMullin.lean \
  > Proofs/Sorry/Mining/NumberTheory/ChuaBaseCompile.log 2>&1 &&
lake env bash -c 'LEAN_PATH=Proofs:$LEAN_PATH lean -DautoImplicit=false -o Proofs/Sorry/Mining/NumberTheory/ChuaSupport.olean Proofs/Sorry/Mining/NumberTheory/ChuaSupport.lean' \
  > Proofs/Sorry/Mining/NumberTheory/ChuaSupportCompile.log 2>&1 &&
lake env bash -c 'LEAN_PATH=Proofs:$LEAN_PATH lean -DautoImplicit=false Proofs/Sorry/Mining/NumberTheory/ChuaProbe.lean' \
  > Proofs/Sorry/Mining/NumberTheory/ChuaProbe.log 2>&1 &&
lake env bash -c 'LEAN_PATH=Proofs:$LEAN_PATH lean -DautoImplicit=false Proofs/Sorry/Mining/NumberTheory/GraphClaims.lean' \
  > Proofs/Sorry/Mining/NumberTheory/GraphCompile.log 2>&1
```

All four commands exit0. Base:5 intentional warnings/16 axiom records. Chua:0
warnings/22 records. Probe:no warnings/errors. Graph:17 intentional warnings/30
records. Across the three mathematical modules, all68 theorem declarations have
printed transitive axiom reports:46 supports without sorryAx and22 intentional
admissions with sorryAx. Supports use only ordinary propext/Classical.choice/Quot.sound;
no `native_decide` or enlarged trust mechanism. The fresh final graph log is
byte-identical to the independently inspected log, SHA256:

`38092beedc9dc6193d9543b414384a50a258c54faea222c5e5b347063bd796cb`

### Exact experiments — exit0, not universal proofs

```sh
/opt/sage-10.9/bin/python Proofs/Sorry/Mining/NumberTheory/GraphExperiments.py
```

`GraphExperiments.log` records Python path/import success, Sage10.9,
`proof.all=True`, explicit proof-enabled factor/primality checks, distinct-node
level counts0..8 `[1,1,1,1,1,2,4,9,24]`, roots19/29, all42 concrete table witness
path pairs and endpoints, and first six largest-factor labels
`[2,3,7,43,139,50207]`. Measured arithmetic runtime0.011388s. These42 witnesses
are not certified reachable from1 and do not establish infinite occurrences.

Chua's proof work used Lean/compiler API probes rather than claiming a new Sage
recurrence experiment. Interpreter/import success and small divisor/sagedoc availability
probes are retained in `ChuaSageDiagnostic.log`; they are not computational proof
claims. Round-1 executable experiments and evidence remain unchanged.

### Ledger and local consistency — exit0

```sh
python3 Programs/ConjectureMining/ledger.py --repo . validate --json
python3 Programs/ConjectureMining/ledger.py --repo . merge \
  --output /tmp/numbertheory-round2-frontier.json
python3 -m unittest Programs/ConjectureMining/test_ledger.py
python3 Proofs/Sorry/Mining/NumberTheory/Round2Validate.py
```

The final validation has **no diagnostics**; merge exits0 and its output parses
(schema_version1,3 manifests,28 merged frontier entries). All12 CLI tests pass.
The local validator checks final declaration/print/log matching, axiom partitions,
warning counts, all accepted artifact hashes, retained ledger-prefix hashes,
31 unique cumulative claim IDs,22 formalization edges/links, G12q null links,
writer-delta agreement, reviewed graph/log hashes, Python syntax and cleanup.
Raw results: `Round2LedgerValidate.log`, `Round2LedgerMerge.log`,
`Round2LedgerTests.log`, `Round2Validate.log`. The merged JSON is a derived
repository-wide artifact in `/tmp`, not a new authoritative manifest; the durable
number-theory frontier is in `manifest.json` and the next section.

An earlier final-check chain failed with two metadata diagnostics (G12 missing
file link; G12q empty declaration). Those were inspected and corrected, then the
actual validate+merge+validator chain reran successfully. Initial proof-development
failures and historical16-admission builds are not counted as final validation.
The final logs supersede the failed attempt; this paragraph preserves its outcome.

## Durable frontier for a future bounded round — not started here

| Entry / status | Evidence and next concrete action |
|---|---|
| `arXiv:1508.03039` — **EXPLORED**, original record retained; `:round2-outcome` supersedes its unread status | Full pinned source inventory and independent review completed. Reuse these records; do not fetch it as an unread lead or count its duplicate claims again. |
| `booker2016:Chua-equivalence` — **COMPLETED**, `:round2-completed` supersedes its former obligation | Reuse proved squarefree/freshness/unique-subset/complement/full-product theorems. Do not repeat the task or confuse it with Chua prime coverage. |
| `booker-irvine2016:kernel-bridges` — **ACTIONABLE** | Begin with actual-path distinct-prime/seed-coprimality invariants, then equal-endpoint path lengths. Use those for CRT/root-set equivalence and finite-count enumeration completeness. Do not use admitted conjectures for supports. |
| G11/G12q/G19/G20/G21/G22 — **BLOCKED as recorded** | Need specified graph measure; quantified coprime estimate; exact chain-extremum formulation; sourced planarity polarity/normalized progression class; or an actual pair-count growth formula, respectively. Keep original prose and do not choose arbitrary repairs. |
| `booker2016:C2-seed-scope` — **UNRESOLVED** | If clarification is selected later, inspect primary Mullin/Shanks texts. Union-of-path edge coverage is not one covering infinite path; this graph paper does not settle C2's convention. |
| `arXiv:1511.00601` — **UNSELECTED source-cited lead** | Squarefree-values neighbor found in primary bibliography and bounded metadata. If selected later, retrieve/pin/read full source and inventory before new Lean claims. |
| `arXiv:1107.3318v2` — **UNSELECTED reference lead** | On Mullin's Second Sequence of Primes; OpenAlex W2050171281, DOI10.1515/integers-2012-0034. If selected later, read primary text and deduplicate largest-factor/graph claims first. |
| Prior Wooley/residue-class/typo/C4/C5 frontier entries — **RETAINED**, not explored anew | Original reasons/actions remain in the cumulative manifest. Choose at most a bounded next task; no claim that all leads were exhausted. |

The recommended immediate future support task requires no new primary selection:
prove the graph path prime-label and root-coprimality invariants against the
already reviewed objects. The next round must choose its own bounded scope; this
round makes no claim of exhaustive discovery and does not begin that work.
