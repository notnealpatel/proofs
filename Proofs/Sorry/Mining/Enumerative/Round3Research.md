# Enumerative round 3: Craig–Pun continuation evidence

## Selection and version boundary

This round follows **R3-DJ-kregular-unified**, not a fresh seed search. The accepted Dong–Ji source `arXiv:2303.05243v1`, bibliography line 1228, names William Craig and Anna Pun, *A note on the higher order Turán inequalities for k-regular partitions*, Research in Number Theory **7** (2021), Article 5. A concise scholarly/web search resolved **DOI [10.1007/s40993-020-00228-8](https://doi.org/10.1007/s40993-020-00228-8)**. The publisher page confirms the title, authors, article number, and publication on 3 January 2021. Its full text is subscription-only: both the article URL and PDF URL returned the same **276580-byte HTML preview**, not a PDF or complete journal text. The preview supplies the abstract and twelve bibliography entries only. We do not claim to have read the journal version.

The author's [research page](https://sites.google.com/view/williamcraignavy/research) links that exact DOI/title to [arXiv:1911.05264](https://arxiv.org/abs/1911.05264). This is an evidenced identity edge, not a guess based on similar titles. The arXiv landing page identifies the current version **v4, 20 August 2021, 18:57:33 UTC** (first submitted 13 November 2019; intermediate v2 2 June 2020 and v3 14 November 2020). We select and inventory **only arXiv:1911.05264v4**, the accessible complete counterpart of the cited journal work. It is not asserted byte-identical to the journal. The v4 abstract says cubic Jensen shift 94; the publisher abstract says 95. These texts must not be silently conflated.

`tool_arxiv 1911.05264` retrieved `main.tex`, **989 logical lines (988 LF separators; no terminal newline), 50773 bytes, SHA256 `917d2a8fcfc85ecdd7080a0b6837c718142eca3615cd537347f8f88815cab379`**, at `/tmp/yah/dl/01a17150-ed55-71aa-ab8a-e84987b5d2e7/arXiv-1911-05264/main.tex`. The tool supplied no `citation.bib`. To close that reading gap, the full version-pinned [v4 PDF](https://arxiv.org/pdf/1911.05264v4) was fetched (145320 bytes) and all **eight pages**, including the complete twelve-entry bibliography on pages 7–8, read. `pdftotext -layout` produced `/tmp/craigpun-v4-pdf.txt`. The PDF's first page explicitly identifies v4. `CraigPunInventory.md` retains complete paper inventory and exact source-to-definition mapping. The source misspells Craig as “Criag”; the actual author page and metadata fix identity, not mathematics.

Exactly **one new primary work/version** was selected. It is short and has precise new statement-coverage targets, so no fallback or huge survey was selected. Neither the Chen survey nor any search-result neighbor is represented as a fully inspected paper. The absence of `citation.bib` from extracted TeX does not mean that the paper has no references.

## Bounded OpenAlex hypergraph expansion

Two bounded lexical searches (the full cited title/authors, followed by reordered title terms) each returned five of an advisory seventeen results and did **not** return the intended paper. Search failure did not establish absence. The publisher DOI obtained via web search was used directly for `references` and `citers`, both resolving to **W3119633726**. The seed abstract is **missing** in those OpenAlex responses; the primary abstract was read directly. Its typed retrieval references include arXiv DOI `10.48550/arxiv.1911.05264` and the publisher DOI. Metadata and provider records are leads, not reconstructed mathematical assertions.

`references 10.1007/s40993-020-00228-8` reports ten indexed references, returns the first five valid distinct IDs in provider order, all resolved, with `truncated=true`. The five selected edges are Craig–Pun →:

| OpenAlex work | Primary bibliography match | Stable locator |
|---|---|---|
| W1756606122 | Dimitrov, *Higher order Turán inequalities*, [4] | DOI 10.1090/S0002-9939-98-04438-4 |
| W1898832443 | Schur–Pólya, *Über zwei Arten von Faktorenfolgen…*, [11] | DOI 10.1515/crll.1914.144.89 |
| W2004035056 | DeSalvo–Pak, *Log-concavity of the partition function*, [3] | arXiv:1310.7982; DOI 10.1007/s11139-014-9599-y |
| W2023391813 | Hagis, *Partitions with a Restriction on the Multiplicity of the Summands*, [6] | DOI 10.1090/S0002-9947-1971-0272735-1 |
| W2073306451 | Szegö, *On an inequality of P. Turán concerning Legendre polynomials*, [12] | DOI 10.1090/S0002-9904-1948-09017-6 |

The full primary bibliography verifies each of these citation directions. Hagis shares the actual restricted partition family and is used for the asymptotic estimate in §2.2; the others are background citation edges, not automatically shared enumerative objects. None of these five primary texts was retrieved or inventoried this round. The provider's ten is not the paper's twelve-entry bibliography.

`citers` reports seventeen citing works and returns five, ordered `publication_date:desc` with provider-defined ties, `truncated=true`:

- W7160501647, *Real-rootedness of quartic Jensen polynomials associated with pod(n)*, DOI 10.1142/S1793042126500983;
- W7133345271, *Statistical inequalities on partition norms*, DOI 10.1007/s11139-026-01350-4;
- W7117353422, *Asymptotics and inequalities for the distinct partition function*, DOI 10.1515/forum-2025-0238;
- W7115929451, *Inequalities for k-regular partitions*, DOI 10.1007/s40993-025-00684-0;
- W4416423991, *Asymptotic of the plane overpartition with explicit error terms*, DOI 10.1016/j.jnt.2025.10.010.

These five are **provider-indexed incoming citation leads only**, not content-verified primary edges. They were not selected or fetched; no claim about resolving a conjecture is inferred from their titles/abstracts. The plausible k-regular and distinct-partition neighbors remain bounded round-4 actions. Raw enriched/provider envelopes remain at `/tmp/yah/spill/01a17150-ed55-71aa-ab8a-e84987b5d2e7/openalex-YMlzJOm.txt` (references) and `openalex-zHRQAjw.txt` (citers). Results are nonexhaustive, not a literature review.

## OEIS seed attempt and semantic deduplication

A focused OEIS search for partition log-concavity/Sloane, followed by a restricted-regular-partition conjecture search, led to the actual [A000009 internal entry](https://oeis.org/A000009/internal). Retrieved revision **#609, 14 October 2026** defines distinct/odd-part counts and contains two explicit Zhi-Wei Sun conjectures: nondividing distinct-partition-number summands (14 April 2023) and `q(n)` dividing none of `p(n),p(n)−1,p(n)+1` for `n>7` (20 May 2023). Neither is Sloane's eventual-log-concavity conjecture. A000009 is already mentioned in accepted round-2 research, so it is **not an absent-repository OEIS identifier** or a new seed. Its two different statements were not arbitrarily promoted into selected-paper targets. They are excluded OEIS leads, not an inventory of another primary paper.

A000009's cross-reference explicitly identifies the same regular-partition family for k=3,4,5 as **A000726, A001935, A035959**. Each internal entry was fetched and read for its definition and conjectural material:

- A000726 revision **#131, 15 October 2026**: no part multiple of 3;
- A001935 revision **#201, 28 September 2026**: no part multiple of 4 (also an equinumerous even-multiplicity description);
- A035959 revision **#96, 5 November 2025**: no part multiple of 5.

These three identifiers were absent from the inspected Proofs/Palomar text corpus before the batch, but **none of these fetched entries contains a conjecture**. Identifier absence plus matching objects is not discovery of an OEIS conjecture. Therefore round 3 adds **no seed record**, truthfully retaining the prior seed and this unsuccessful bounded search evidence. No assertion of exhaustive OEIS absence is made.

Deduplication first inspected accepted `PartitionClaims.lean`, `DongJiClaims.lean`, inventories and manifest. Then targeted searches in `Proofs/Enumerative`, `Proofs/Sorry/Enumerative`, `Proofs/Sorry/Mining` and `Palomar` covered Craig–Pun, arXiv1911.05264, k-regular terminology, Jensen/hyperbolicity, LC and the relevant IDs. Widened `.lean` searches across **Proofs and Palomar** found no existing k-regular count/Jensen-minimum theorem. `CanonPermutationPattern1213.lean`'s k-regular **lattice words** are a different class; general log-concavity/convolution results in `KeilsonGerberUnimodalConvolution.lean` and `GlasbyPasemanLogConcaveTwo.lean` are not statements about these partition counts. This is scoped negative evidence, not exhaustive mathematical novelty.

Actual known semantic overlaps are retained, not counted as new open discoveries: CP's ordinary cubic historical conjecture repeats DJ-H1; ordinary eventual Jensen hyperbolicity repeats DJ-H2 up to the source's one-index shift (eventual existence, not a fixed cutoff); CP's k=2 LC/cubic table specializes to DJ-H3 after an Euler counting bridge; the k=3,4,5 degree2/3 rows recover DJ-H4 with **center = Jensen shift + 1**. The degree4 rows, fixed-degree eventual stability in k, and degree-asymptotic ratio proposals are distinct statement-coverage items in the inspected repository. Historical conjectures resolved by this source or reported resolved by Dong–Ji are not claimed as new open problems.

## Work boundaries and evidence layers

One writer owns complete full-source inventory plus new Lean, a second child owns exact Sage experiments, and a separate read-only reviewer independently challenges original-source fidelity. At most three descendants are active. The parent owns discovery/deduplication, manifest integration, preservation audit and final integrated checks. All outputs are exclusively below `Proofs/Sorry/Mining/Enumerative/`; no root config, other team's records, revision management or trunk adoption is performed.

Tool availability, focused leandoc/signature probes, explicit Sage Python configuration, exact commands, elapsed runs and admission dependencies are recorded in `CraigPunLeanChecks.md` and `CraigPunExperiments.md`. Final independent review and integrated checks are recorded separately in `Round3Review.md`. Paper inventory completeness, Lean elaboration, transitive axiom audits, finite arithmetic checks and actual ledger-schema validation remain different claims.
