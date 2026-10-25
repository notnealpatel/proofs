# Enumerative mining — round 1 research ledger

## Scope and seed decision

One seed is selected: **OEIS A346160**, the conjectural sharp eventual log-concavity cutoffs for partitions into perfect kth powers. This is an OEIS-indexed conjecture: the OEIS entry defines the sequence and lists values, while the selected primary paper explicitly labels their correctness/minimality a conjecture. The OEIS entry itself does **not** label a comment `Conjecture`.

Source: <https://oeis.org/A346160/internal>, entry revision `#55 Apr 05 2024 08:20:58`, retrieved in this round. Its `%N` is “a(n) is the smallest K such that the power partition function P_n(k) is log-concave for all k > K.” `%S` is `0,25,1041,15655,637854,2507860,35577568`; offset `0,2`. The entry links arXiv:2404.03153. Its examples give looser/off-by-one ranges (`k > 24` for exponent 1, `k > 1042` for exponent 2, `k > 15656` for exponent 3) inconsistent with its definition/data. We follow the **primary paper's explicit n>N cutoffs**, not silently merge these conventions. Exponent zero is outside the selected conjectural table and is not encoded.

### Repository novelty, not literature novelty

Before selecting the seed we searched all `Proofs/` and `Palomar/` for identifiers `A346160`, `A001156`, `A003108`, `A046042`, for power/square-partition terminology, threshold values, and log-concavity/unimodality terminology. No equivalent power-partition threshold or multiplicative exception-classification statement was found. This is scoped negative evidence, not proof of exhaustive semantic absence.

Existing neighbors were inspected rather than confused with novelty:

* `Proofs/Enumerative/PartitionPerfectPower.lean` and `Proofs/Sorry/Enumerative/PartitionPerfectPower.lean` concern ordinary partition **numbers being perfect powers**, not partitions **into perfect-power parts**. They are different statements.
* `Proofs/Enumerative/PartitionAntichain.lean` and `Proofs/Sorry/Enumerative/A000041SunAntichain.lean` concern additive divisibility-antichain representations using ordinary partition numbers, not our conjecture.
* `Proofs/Enumerative/BirchErdosQaryPartition.lean` already defines `qary q n`, counting partitions into powers of q, and proves a bijection, recurrence, and monotonicity. The selected paper's m-ary subsidiary conjecture is in this **already-formalized object family** (though its inequality is not equivalent to the existing theorems). This overlap is explicitly inventoried; it is not a second new seed, and we avoid building duplicate m-ary infrastructure.
* `Proofs/Enumerative/GlasbyPasemanLogConcaveTwo.lean` concerns ratios of partial binomial power sums, not restricted partitions.
* A005148 and its equivalent hypergeometric/modular families are excluded.

## Primary source and version

Selected and fully inventoried source: **Arindam Roy**, *Log-concavity And The Multiplicative Properties of Restricted Partition Functions*, **arXiv:2404.03153v4**, revised **10 May 2025 14:57:53 UTC**. Canonical pinned URL: <https://arxiv.org/abs/2404.03153v4>. The fetched unversioned source was resolved against the landing page, which identifies v4, and the TeX itself names Roy as sole active author (Benfield's author block is commented out).

The sole TeX source has 868 lines; SHA-256:
`350b291c53d0ecb0b1ca5b8590b9fab50d6001578ca44718a8a78bf450ea6a8e`.

The full source download remains outside the repository; the inventory records locations and faithful statements instead of committing a large source archive. OEIS's older link attribution to “Brennan Benfield and Arindam Roy” is retained as historical metadata, **not** used as v4 authorship. OpenAlex maps this arXiv record to `W4394007202`, published DOI `10.1007/s00026-026-00847-5` (2026). The journal version was not read; no claim of inventory coverage for that later version is made.

## Discovery graph and retrieval limitations

1. OpenAlex lexical search `partition numbers log concavity conjectures higher order Turan inequalities` returned five results, including Dong–Ji, arXiv:2303.05243 (`W4323925759`). This was a lead, not an inferred conjecture statement.
2. A focused web result for distinct partitions pointed directly to arXiv:2404.03153 and its explicit A346160 table. Known arXiv locators were fetched directly using `tool_arxiv`.
3. OpenAlex lexical search of the selected paper's title returned `W4394007202` with the arXiv and journal locators. Its **references** query and **citers** query both returned **zero indexed neighbors** (provider limit five). This emphatically does not mean that the paper has no bibliography or no actual citers. Its source has a bibliography; indexing is incomplete.
4. The initial Dong–Ji lead's references and citers also returned zero indexed neighbors. arXiv:2303.05243 was downloaded but not selected for full inventory or formalization. It is frontier-only, not a second inspected selected paper.

These are bounded, nonexhaustive neighborhoods, not a complete literature traversal. Manual bibliography edges are justified only where the selected source actually supplies them.

## Documentation and environment

* `leandoc` is available at `/home/exedev/go/bin/leandoc`. Queries return envelope objects, not arrays. Concept queries `natural number partitions` and `restricted integer partitions` were followed by exact queries `Nat.Partition` and `Nat.Partition.restricted`. The first is a multiset of positive naturals summing to n; the second filters partitions by a predicate on every part. `Nat.Partition.mem_restricted` missed; a miss is not API absence. Compiler probes and focused source inspection settle the implementation.
* `sagedoc` is available at `/home/exedev/bin/sagedoc`. Initially `SAGEDOC_PYTHON` was unset; Sage is installed at `/opt/sage-10.9/bin/python` (the `sage` launcher points to `/opt/sage-10.9/bin/sage`). Exact Sage runs explicitly configure the interpreter. `sagedoc Partitions` documents `parts_in` as positive distinct allowed part sizes, not colors or multiplicity labels.
* Intended Lean: `leanprover/lean4:v4.33.0-rc1`, repository `autoImplicit=false`, prebuilt Mathlib present. No lakefile or umbrella changes are made. All long compilations/experiments run via `tool_task` with explicit timeouts.

## Coverage and artifact map

* `PaperInventory.md`: complete selected-v4 source reading, every explicit conjecture/question/open problem, including historical resolved conjecture mentions, ambiguities and scope overlaps.
* `PartitionClaims.lean`: actual restricted-partition object definitions, faithful feasible claim types, meaningful support proofs, explicit admission boundaries.
* `LeanChecks.md`: exact elaboration commands, diagnostics and proof-dependency audit.
* `Experiments.py`, `Experiments.md`: executable exact arithmetic tests and executed ranges, independent enumeration checks, witnesses and limitations.
* `Review.md`: completed independent source-to-statement review and integrated check record.
* `manifest.json`: fixed-location machine-readable round ledger. It distinguishes blocked, refuted, admitted and proved claims.

A compiled statement with `sorry` is not a proof. A finite computation is not a universal theorem. Every conclusion in the final report is bounded accordingly.

## Round 1 result

The complete batch consists of the eight files listed above (including this ledger). The full selected-source inventory contains three current conjectures, two final questions, one prose cutoff problem and two informal research directions; historical and answered material is separately retained. The full square table and five least-cutoff values are faithfully stated with exactly two explicit admitted proofs. The printed m-ary table remains as its actual source proposition and is negated by the admission-free Lean theorem `not_maryTableClaim`; no correction is silently substituted.

Active-workspace Lean compilation under `-DautoImplicit=false` passed with only those two admission warnings; the refutation and all audited support proofs are independent of `sorryAx`. An independent read-only source-to-Lean reviewer found no actionable semantic or dependency defect and independently reran the compiler. Exact Sage 10.9 experiments were rerun successfully: 217 independent small-object checks agree, the square classifier has no mismatch through 250, and the binary table counterexample is reproduced. The tested square/cube cutoff windows are finite evidence only, not universal tail proofs. See `Review.md`, `LeanChecks.md`, `Experiments.md` and `manifest.json` for exact commands, dependencies, bounds and remaining blockers.

Finalized child artifacts were copied into the active workspace without changing finalized child workspaces. No campaign-integration tool was exposed, and no shared trunk was adopted. All delivered changes remain within `Proofs/Sorry/Mining/Enumerative/`; no shared build configuration or umbrella import was edited. The manifest preserves round-1 evidence and lists concrete next actions for subsequent rounds.


## Preserved source provenance and manifest schema correction

Roy sole active author; v4 revised 10 May 2025. Full 868-line paper.tex read sequentially, including comments, disabled drafts and bibliography; SHA256 350b291c53d0ecb0b1ca5b8590b9fab50d6001578ca44718a8a78bf450ea6a8e, 62890 bytes. Version association is from retrieved current source plus landing-page metadata and active-author agreement, not an embedded TeX version. PaperInventory.md gives exact coverage and full table entries. Later journal DOI 10.1007/s00026-026-00847-5 was not inspected; inventory_complete does not apply to it or the literature.

This provenance was moved out of the unsupported manifest paper field `source_evidence` into this research ledger. The accepted ledger validator was invoked read-only from the adopted ledger workspace because this assigned baseline does not contain Programs/ConjectureMining/ledger.py. Its pre-fix run exited 1, identifying exactly that one schema error; missing Graphs and NumberTheory manifests were informational. The earlier custom local assertion script did not reject unknown paper fields and was not a substitute for accepted integration validation. See Review.md for the exact accepted command and correction results. Lean content was not changed.
