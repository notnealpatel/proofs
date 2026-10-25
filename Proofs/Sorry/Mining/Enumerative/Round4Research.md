# ROUND4 research: one indexed citing primary, not a new campaign round

## Selection, canonical retrieval and scope

The accepted `Round3Review.md` and cumulative manifest were the starting point.
The selected action is **R4-CP-later-kregular**, the already recorded incoming
OpenAlex edge **W7115929451**, DOI **10.1007/s40993-025-00684-0**. Exactly ONE
new primary was selected: Bernhard Heim and Markus Neuhauser, *Inequalities for
k-regular partitions*, Research in Number Theory **12**, article **3** (2026),
published online **18 December 2025**, received 16 June 2024, accepted 5 November
2025. The DOI's 2025 component and index year are not the volume year.
The Larson–Wagner fallback was **not retrieved or selected** this round.

Direct canonical requests succeeded, before any new metadata lookup:

* `https://link.springer.com/article/10.1007/s40993-025-00684-0` — HTTP200,
  347063-byte HTML; SHA256
  `1fdbff0c965fdee4380d9e9869e17df7ddb014963d9163d927d94ff101a98046`.
* `https://link.springer.com/content/pdf/10.1007/s40993-025-00684-0.pdf` —
  HTTP200, **281673-byte complete 10-page PDF**, SHA256
  `1e6258038100488c57852a7950caff115b69b47f3222eb341e7078c51e9b5af8`.
  PDF metadata: created 13 January 2026, modified 11 March 2026. This is the
  downloaded published rendering, not an asserted arXiv version or immutable
  publisher revision identifier. Licence: CC BY4.0.
* `pdftotext -layout` produced `/tmp/r4-heim-neuhauser.txt`, SHA256
  `a288a51660b4baf613ed95271b5a04474f3260ad89dfed861e23443f0881708c`.
  Canonical fetched files remain under this session's `/tmp/yah/dl/` downloads.

The parent and source descendant read the FULL extracted primary: p1 definitions
and abstract; p2 introduction and Theorem1.1; p3 generating products, divisor
recursion and Theorem2.1; p4 Table1, Theorem2.2 and start of its proof; pp5–6
all estimates and induction steps; p7 proof remarks and COMPLETE Section4;
pp8–9 both exception tables; p10 data availability and all27 references.
The HTML's first nested article fragment is only an abstract, so it was NOT
mistaken for the full primary. An initial HTML parser attempt failed because
`bs4` is absent; stdlib inspection and the complete canonical PDF succeeded.
Full paper inspection does not establish exhaustive literature coverage.

## Actual citing/shared-object evidence

The old OpenAlex incoming edge was a lead, not source truth. The PDF now
independently verifies it: bibliography **[7]** Craig–Pun, *Higher order Turán
inequalities for k-regular partitions*, Sém. Loth. Comb.84B,23(2020), and
**[8]** Craig–Pun, *A note on the higher order Turán inequalities for k-regular
partitions*, Res. Number Theory7,5(2021), the accepted DOI
10.1007/s40993-020-00228-8. Section4 p7 expressly discusses their higher-order
results and Remark1.3 cutoffs. Shared object: p1 defines p_k(n) as unordered
integer partitions with **no part divisible by k**, k≥2, exactly the accepted
`CraigPunClaims.KRegularPartitions`/`kRegularCount`; multiplicity is unlimited
for allowed parts. The alternative at-most-k−1 multiplicity class is stated
only equinumerous, NOT the same set. The unique empty partition remains count1.
Reference[11] and p7 also explicitly cite the accepted Dong–Ji paper, while
reference[27] cites the accepted Roy arXiv:2404.03153v4. No fallback source or
other paper's content was silently imported as inspected evidence.

## Statement and duplicate audit boundaries

The new effective conjecture is a **CENTER** minimum26 simultaneously for every
k≥30; it refines, and is not equivalent to, accepted CP-P1's unspecified
fixed-degree eventual stability bound. The conditional exception-set corollary
keeps its conjectural premise. The historical k2 case and Craig–Pun eventuality
are duplicates/specializations, not newly open conjectures. The new source
explicitly reports the k2 case proved by Dong–Ji; this is literature status,
not a Lean proof of the accepted count bridge or universal tail.

Two wording defects are retained, not silently repaired:

1. p7 prints ordinary log-concavity iff `n≥25 or n even`, yet lists odd1..25
   as failures and sets N∞=26. At n25 the literal iff is false. It is retained
   as a proposition, NOT admitted as a theorem; exact actual-partition
   enumeration witnesses the failure. The consistent exception-set assertion
   and tail n>25 are encoded separately and labelled as such. This recovers
   the previously blocked Roy H1 statement without changing its text/history.
2. Theorem2.2 lists sorted Table1 exceptions while its local sentence omits
   a≤b. Section2's definitions explicitly use 1<a≤b. Formalizations expose
   this convention and the symmetric min/max extension; they do not declare
   the false literal nonsymmetric all-pairs reading true.

Before adding definitions the accepted objects and all45 source-local manifest
records were inspected. Focused searches in `Proofs/Enumerative/` and
`Proofs/Sorry/Enumerative/` for k-regular, Bessenrodt, Beckwith, Nicolas,
DeSalvo, log-concavity and Jensen found no additional equivalent k-regular
classification or effective k≥30 statement. The regular lattice-word mention
is a different object. Glasby–Paseman and Keilson–Gerber cover general finite
log-concavity mechanisms, not these partition counts. Ordinary
`Candidates.EulerPentagonalRecurrence.p` uses the identical partition-cardinality
representation; its generating product/recurrence is not the new inequality.
The local Craig–Pun table, Dong–Ji recovered minima and Roy historical ordinary
tail are explicitly cross-referenced in the new inventory. This is scoped
semantic nonduplication evidence, not a repository-wide theorem-equivalence
decision procedure or a claim of new mathematics.

## Documentation and exact environment

`leandoc` is installed at `/home/exedev/go/bin/leandoc`. `--help` is interpreted
as an exact-name miss rather than a help switch. Descendants performed focused
concept then exact API discovery and actual Lean probes; generated doc wording
is not treated as a type signature or proof. `sagedoc` is installed at
`/home/exedev/bin/sagedoc`; its real help text confirms required
`SAGEDOC_PYTHON`. The configured interpreter is `/opt/sage-10.9/bin/python`.
An exact `sagedoc Partitions` lookup returned the constructor documentation.
Experiments use literal source-part filtering, not an unverified assumption
about Sage's `regular=` multiplicity convention. All arithmetic is exact.

## Bounded graph expansion for NEXT frontier only

After selecting and reading the primary, one `references` and one `citers`
OpenAlex request for its exact DOI resolved canonical **W7115929451**.
`references` reported24 indexed neighbors and returned only the FIRST5 valid
distinct provider-order IDs (truncated=true), NOT all27 printed references:

| Indexed work | Stable locator | Source bibliography | Status this round |
|---|---|---|---|
| W1528542528, Ono book | DOI10.1090/cbms/102 | [25] | uninspected metadata lead |
| W1625967200, Bessenrodt–Ono | DOI10.1007/s00026-015-0289-2; arXiv:1403.3352 | [4] | uninspected primary, historical statement recovered only from selected paper |
| W1773638535, Beckwith–Bessenrodt | DOI10.1007/s00026-016-0309-x | [3] | uninspected primary, historical statement recovered only from selected paper |
| W1994253151, Lehmer | DOI10.1090/S0002-9947-1939-0000410-9 | [21] | uninspected metadata lead |
| W2004035056, DeSalvo–Pak | DOI10.1007/s11139-014-9599-y; arXiv:1310.7982 | [10] | actionable original-source clarification of p7 off-by-one |

Only the first result had an available abstract in that response; the others
were missing, not reconstructed. `citers` returned0 of provider count0 under
newest-first cap5. Empty bounded indexing does not establish no later work,
resolution, novelty, or exhaustive neighborhood traversal. Full provider
response retained by the tools at
`/tmp/yah/spill/01a17150-ed55-71aa-ab8a-e84987b5d2e7/openalex-CUhcSEm.txt`.
These graph leads guide the next bounded round and were NOT selected as
additional primary sources here. Original authors' references[4],[3],[10]
independently verify the corresponding citation directions.

## Fresh OEIS attempt and resulting batch

The separate bounded attempt is retained in `Round4OEIS.md`; it must not recycle
ROUND3's negative IDs or promote an unused ID without an actual conjecture.
The final outcome, exact experiments, support-vs-source theorem counts,
independent source-to-code review and integrated checks are recorded in
`Round4Review.md`. Old round-specific validators are historical snapshots and
are preserved; the new supplement audits this exact round rather than editing
old tests to fit a new manifest.
