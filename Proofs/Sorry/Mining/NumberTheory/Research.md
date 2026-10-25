# Round 1 — number-theory mining ledger

## Scope and repository novelty

Base supplied by the campaign: `7df030e77a843a8c720fbe8e76dac15f744e5f86`. Only new files in `Proofs/Sorry/Mining/NumberTheory/` are owned by this batch. No root build configuration is changed. The mining directory did not exist at inspection. Addition chains/integer complexity, practical/Zumkeller numbers and already dense families were excluded from seed selection.

Selected seeds: [A000945](https://oeis.org/A000945), the least-factor Euclid–Mullin sequence; [A167604](https://oeis.org/A167604), Chua's complementary-subset variant. Both ask whether all primes occur. These are two specific related objects, not two names for the same statement (their fourth terms are 43 and 11).

Novelty is relative to the inspected repository, not the literature. Before any Lean writer was dispatched:

* Initial source survey covered `Proofs/Sorry`, `Proofs/Erdos`, and `Proofs/Enumerative` (`*.lean`, `*.md`, `*.json`) for OEIS IDs and prime/divisor/Diophantine family names. It found 650 distinct IDs and dense Brocard, Erdős–Straus, practical, and related families. A first command stopped after the expected missing `Proofs/Sorry/Mining` directory; the subsequent survey actually ran.
* Expanded identifier/alias search over **all `Proofs`** for `A000945|A167604|Euclid.?Mullin|Chua|Mullin` found no pre-existing hit. The broader combined search also included smallest-factor language and product/prime-factor patterns; its hits were unrelated standard factorization lemmas.
* A focused semantic screen enumerated every Lean file below `Proofs` mentioning `minFac`, least/smallest prime factor, or the aliases (60 files). The displayed relevant occurrences concerned factorization lemmas, binomial least factors, arithmetic functions, subgroup bounds, and different sequences—not a recurrence adjoining a prime divisor of one plus the accumulated product, or the complementary-product sum rule. Searches for `Euclid|prime.*generat|recursive.*prime|prod.*minFac|minFac.*prod|1 + ...prod` in the relevant number-theory directories likewise found no matching family. This guards against mere identifier absence, but is not a machine proof of semantic nonduplication across every possible encoding.
* `Proofs/Enumerative/A088212MinPrimeEquals.lean` was read as a nearby least-prime/minimum formalization example. Its shift `n + k²` and CRT/Dirichlet assertion are not either selected statement.

Reproducible primary dedup command:

```sh
rg -n -i 'A000945|A167604|Euclid.?Mullin|Chua|Mullin|primeFactors.*prod|prod.*minFac|minimum.*prime.*factor|smallest.*prime.*factor' Proofs -g '*.lean' -g '*.md' -g '*.json' --max-count 5
```

The absence assertion above refers to the identifiers/aliases, not to all alternatives in this combined command (which returns unrelated hits). Product-only candidate hits were inspected in their displayed mathematical context. NumberComplexity files were screened for duplicates, not selected as campaign material.

## Source retrieval and bounded discovery graph

OEIS text endpoints were fetched successfully (HTTP 200, not search snippets):

* `https://oeis.org/search?q=id:A000945&fmt=text`, 9198 bytes; OEIS `%I` revision `#198 Oct 03 2026 20:32:38`, offset `1,1`.
* `https://oeis.org/search?q=id:A167604&fmt=text`, 4267 bytes; OEIS `%I` revision `#52 Apr 07 2026 08:41:09`, offset `1,1`.

Both `%H` fields directly link `arXiv:1605.08929`. Both give the all-primes question; A167604 additionally has Alekseyev's formula-field quadratic-character conjecture, which the full paper also explicitly reports. Its OEIS initial-step convention is clarified by the experiments rather than silently attributed to the paper.

OpenAlex discovery was deliberately bounded:

1. Topical search `prime divisor conjecture Euclid Mullin sequence`: five results, including `arXiv:2601.21901`, `arXiv:1607.01557`, and unrelated/less suitable leads. No primary mathematical assertion was inferred from those abstracts.
2. One lexical reformulation, `Euclid Mullin prime sequence`: five of 29 advisory matches; the first is selected Booker `W2412425634`, DOI `10.48550/arxiv.1605.08929`. Others include the Euclid–Mullin graph (`W1872981680`, abstract missing), Pollack–Treviño (`W2294721839`), and Naur (`W2051115240`).
3. Lookup of known selected DOI confirmed canonical `W2412425634` and multiple submitted/accepted locations. Source retrieval itself used the known arXiv locator directly, not an OpenAlex text surrogate.
4. `references(W2412425634)`: first five of six indexed references, truncated. Returned IDs `W1566235828`, `W1872981680`, `W2005936791`, `W2033301015`, `W2294721839`. This is not the paper's full bibliography (which has ten entries), and provider identity matching is not automatically trusted: e.g. the first returned work is titled *Recursive Function Theory* with a proceedings DOI, not necessarily Mullin's short research problem.
5. `citers(W2412425634)`: two returned works, `W4286239110` (*Square-free smooth polynomials in residue classes and generators of irreducible polynomials*, arXiv:2201.06663), and `W2496477008` (*A Superpowered Euclidean Prime Generator*, arXiv:1607.05267). Provider count two is advisory; this does not prove only two citers exist.

**Selected primary paper:** Andrew R. Booker, *A variant of the Euclid–Mullin sequence containing every prime*, arXiv:1605.08929. The short accessible paper connects both novel seeds and sharply separates three open questions from proved variants. The arXiv tool downloaded one complete `paper.tex`; full-text inventory and exact source anchors are in `BookerSourceAudit.md`. We do not claim a full journal-version comparison, inspection of any cited paper, or exhaustive literature traversal. Primary downloads remain in scratch storage; only summaries and hashes/locators are retained in this subtree.

## Environment diagnostics

* Project `lakefile.toml` defines the `Sorry` library with `srcDir = "Proofs"` and repository-wide `autoImplicit = false`. No change was needed to register these files; explicit `lake env lean` checks are necessary because default targets need not import them.
* `lake env lean --version` succeeded: Lean 4.33.0-rc1, commit `62eed1db4d67327ec8120be05f1a1b0847d74561`, release x86_64 Linux.
* `leandoc` exists at `/home/exedev/go/bin/leandoc`. `leandoc --help` is parsed as an exact query and returns `{"mode":"miss","matches":[]}`, not usage text. Exact `leandoc Nat.minFac` returned its definition; concept search `leandoc 'Nat minFac prime dvd'` returned a large JSON object (not an array) with useful hits. Exact follow-ups `Nat.minFac_prime`, `Nat.minFac_dvd`, and `Nat.minFac_le_of_dvd` returned signatures/source bodies. Documentation is not compilation evidence.
* `sagedoc` exists at `/home/exedev/bin/sagedoc`; `sagedoc --help` printed its real CLI. An initial `sagedoc factor` succeeded despite shell `SAGEDOC_PYTHON` being empty, so that alone did not establish the index interpreter. Experiments explicitly configure the direct intended Python and verify it.
* `sage` resolves to `/opt/sage-10.9/bin/sage`. The traditional `sage -python` probe **failed** with unsupported-argument exit 2. `sage --help` confirms this installation's different CLI. The direct executable `/opt/sage-10.9/bin/python` exists; subsequent experiment diagnostics are recorded separately. A guessed `local/var/lib/sage/venv-python*` path did not exist; this was an environment-path guess failure, not Sage unavailability.

Final Lean checks, proof-dependency audit, semantic reconciliation and bounded exact experiment outcomes are recorded in the manifest and companion files. Any declaration containing `sorry` is a statement formalization, **not a proof of an open conjecture**.

## Round-1 outcome and artifact index

The complete selected primary paper yields **five**, not merely the three
coverage questions highlighted early in discovery, open/conjectural claims.
`BookerSourceAudit.md` inventories all five with anchors and retains the
solved contextual results and a source typo separately. `EuclidMullin.lean`
encodes all five actual mathematical claims using genuine recurrences;
`LeanAudit.md` is the semantic clause map and complete axiom/compilation log.
`Experiments.py` and `Experiments.md` retain reproducible exact Sage code,
bounds, environment, and outcomes. `manifest.json` is the cumulative,
fixed-location round-1 machine-readable ledger and forward frontier.

Checked in the integrated workspace:

- One new Lean module, compiled directly with `autoImplicit=false`: exit 0,
  exactly five intentional `sorry` warnings.
- Five source claims formalized with admitted proofs; **zero** newly proved
  or refuted source conjectures. Eleven elementary support theorems have
  kernel-checked proofs whose printed axioms do not contain `sorryAx`.
- Exact Sage 10.9 first-eight A000945 and first-sixteen A167604 terms match
  OEIS; all sixteen least-character-prime checks agree. Exact residue-set DP
  checks every one of the 168 primes at most 1000, finding only the two
  source-excluded exceptions 5 and 7 (each missing residue 4). These are
  bounded tests, not universal proofs.
- JSON/Python syntax, manifest declaration links, and all 16 printed axiom
  records checked by a separate Python validation task: exit 0.

Remaining source-fidelity qualifications are explicit, not hidden in proof
holes: the ordinary-path seed wording is ambiguous; the first denominator
2 is outside ordinary Legendre notation; and the squarefree-prefix bridge
between Chua's displayed divisor-product recurrence and subset choices is
mathematically understood but not yet a Lean theorem in this artifact.
The full selected-paper inventory is complete; the surrounding literature
and semantic repository-equivalence screening are explicitly bounded.

Independent full-primary-text semantic review returned a **qualified pass**
with no actionable meaning defect. `SemanticReview.md` preserves its
per-claim findings and nonvacuity audit; C2 seed and C4 symbol-domain
interpretations remain explicitly qualified rather than declared resolved.
