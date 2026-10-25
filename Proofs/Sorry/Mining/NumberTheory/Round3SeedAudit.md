# Round3 OEIS largest-factor seed and semantic-duplication audit

## Canonical entry, not a new mathematical object

Canonical **A000946** was retrieved2026-10-25 from OEIS (all HTTP200):

| Endpoint | Scratch basename under `/tmp/yah/dl/01a17150-ed55-71aa-ab8a-e84987b5d2e7/` | Bytes | SHA256 |
|---|---|---:|---|
| `https://oeis.org/A000946/internal` | `fetch-1792908658150-817017d.html` |17126|`2c7294961f1404f4e7ad58c2a8f7939ec0e48cd0ae03b7811312bd6699e2aa1a`|
| `https://oeis.org/search?q=id:A000946&fmt=json` | `fetch-1792908659101-951b1fd.json` |6055|`3ada92b066b7829ed62c48b670431cebee94067c267009363916880af86d326f`|
| `https://oeis.org/A000946/b000946.txt` | `fetch-1792908660100-3408b7f.txt` |425|`5dc09f920a5f5eb66b22d3493df2ce996011abac9036355990e1e61375c22c2b`|
| `https://oeis.org/A000946` | `fetch-1792908661100-c32bca5.html` |22578|`dcc0b734d1cbe00bc36d280cadee446fc530b9349d7903b604bcbb7c981fc156`|

The delegated bounded reader inspected these entry formats; this lane independently
read the decisive canonical JSON fields. JSON revision143, time
`2026-07-18T16:23:43-04:00`, offset`1,1`, keywords`nonn,nice`. Internal is HTML
containing the record, not plain text. JSON displays12terms; b-file extends through
index14. This is a retrieval/display limit, not an inconsistency.

Literal name/definition: **a(1)=2; a(n+1) is the largest prime factor of
1+Product(k=1..n)a(k)**. First10:

`2,3,7,43,139,50207,340999,2365347734339,4680225641471129,1368845206580129`.

The two substantive canonical comments say Cox–van der Poorten exclude
5,11,13,17,… (A216227), and quote Booker's abstract that infinitely many primes
are omitted. The entry does **not** itself assert infinitely many descents,
relative prime density0, universal membership-algorithm termination, or Sylvester
squarefreeness. The displayed terms witness one descent P9>P10, not infinitely
many. Cross-references: A000945,A005265,A005266,A216227. Direct links include
Booker's journal abstract (`http://www.integers-ejcnt.org/a4self/a4self.Abstract.html`),
arXiv1508.03039, CV DOI10.1017/S1446788700006236, Mullin
DOI10.1090/S0002-9904-1963-11017-4 and Naur
DOI10.1090/S0002-9939-1984-0722412-X. None was selected as another paper.

**Disposition:** do not advertise a mathematically new OEIS seed. The accepted
`EuclidMullinGraphClaims.rightmostNode` already IS this largest-factor orbit in
prefix-node form. `largestTerm n := largestPrimeFactor(rightmostNode n+1)` is its
edge label, source indexn+1. New `prefix_product` and `largestTerm_zero` prove the
index/product bridge. Identifier absence and mathematical absence differ.

## Entire Proofs AND Palomar search, bounded semantic inspection

The delegated reader originally reported **2028 regular files / 32,072,612 bytes**
(1856 Lean,83 Markdown,34 JSON,25 YAML,11 Python,14 log,5 TeX), describing these
as preaddition accepted-base counts, and reported2027 nonempty files. **That
scope/count attribution is superseded and was not reproducible at the pinned
accepted base.** These figures remain here solely as provenance of the delegated
report, not verified accepted-base evidence.

The independent final reviewer enumerated the immutable accepted base
`717ac364c4ec1877ea21c1cd3777f1f8dce4541e` through read-only `jj file list/show`:
**2019 tracked files / 31,892,524 bytes** under the entire `Proofs/` and `Palomar/`
trees:1854 Lean,78 Markdown,34 JSON,25 YAML,9 Python,14 log,5 TeX.
At reviewed source revision `84817fda846c96b8cf404920aa6ddae22aba4193`, the scope is
**2028 files / 31,957,468 bytes**, including nine new source-lane artifacts.
The sole empty file is `Proofs/AlgComplexity.lean`.
The reviewer repeated full-tree lexical screens at that source revision,
excluding those nine additions, and inspected decisive candidate definitions and
types. No accepted file was modified. See `Round3SourceReview.md` for the exact
review scope and limits.

Reproducible screens (run from repository root):

```sh
rg -n -i 'A000946|Euclid.?Mullin|rightmostNode|largestPrimeFactor|Poorten|Sylvester sequence|primeFactors\.sup id' Proofs Palomar
rg -n -i --glob '*.{lean,md,json,yaml,py,tex}' '(infinit(e|ely|ude|y).{0,100}(strict )?(descen|drop)|((strict )?(descen|drop)).{0,100}infinit(e|ely|ude|y))' Proofs Palomar
rg -n -i --glob '*.{lean,md,json,yaml,py,tex}' '(natural density|density[-_ ]?(zero|0)|zero[-_ ]density|density.{0,80}(among|of).{0,40}primes|primeCounting.{0,100}(range|image))' Proofs Palomar
rg -n -i --glob '*.{lean,md,json,yaml,py,tex}' '(van der Poorten|Poorten|A216227|algorithm.{0,80}(decid|membership)|decid(e|able|ability).{0,80}(membership|range of|sequence))' Proofs Palomar
rg -n -i --glob '*.{lean,md,json,yaml,py,tex}' '(Sylvester.{0,40}sequence|sequence.{0,40}Sylvester|squarefree.{0,100}[asx]\s*\*\s*\([asx]\s*[-−]\s*1\))' Proofs Palomar
```

**Superseded delegated hit-count report, not independently reproduced totals:**
A0009461file/1line (only an old search command in
GraphSourceAudit.md149), Euclid–Mullin23files/318lines, rightmostNode3/23,
largestPrimeFactor5/45, Poorten0/0, exact “Sylvester sequence”0/0.
Delegated semantic candidates reportedly inspected: descent9lines/6files, density35/12,
algorithm52/40, Sylvester3/2, broad object348/29. The independent reviewer repeated
the screens and decisive candidate inspections, but did not certify these old
hit totals. No combined target-object hit
occurred in Palomar. These are lexical screens followed by candidate
**definition/theorem-type** inspection, not a proof that no renamed encoding
could exist anywhere.

### Exact duplicate and distinctions

- `GraphClaims.lean`133–140: genuine largest-factor supremum and rightmost prefix
  recurrence, exactly A000946 after exposing labels. Supports391–417 establish
  safe prime/divisor use, positive nodes and level membership. **Reuse it.**
- `BookerSourceAudit.md`51–56,236–237 already describes largest-factor generation
  and infinitely many omissions; `GraphSourceAudit.md`73 also records the resolved
  historical question. A new paper or absent identifier does not erase this.
- Accepted `EuclidMullin.lean`23–34 is instead the **least-factor** orbitA000945.
  Its C1 coverage claim is the M01 semantic duplicate, not any new largest-factor
  assertion. Its C2 finite-seed ambiguity remains unchanged.
- Accepted G07 `rightmost_branch_equidistribution` counts cumulative nodes modulo
  fixed115908845, not prime labels among primes. It is not M13.
- Other largest-factor objects inspected were unrelated:
  `A165978Refutation.lean` (decimal append1), `A399155CountsStepsReach.lean`
  (subtract largest factor), `A080210DisjointCovering.lean` (totient formula),
  `E683.lean` (binomial coefficient), `A364883PrintedValueOccurs.lean` (n³−n).

### No equivalent claim found in inspected corpus

- **M06 infinite descents:** near hit `A229989Refutation.lean:a229989_drops_infinite`
  concerns prime counts in moving intervals with drops−1, not the Mullin orbit.
  Other “infinite descent” hits concern proof techniques.
- **M13 relative prime density0:** near hits `A231817MultiplicativeDigitalRoot.lean`,
  `GroupPerfect.lean`, `Erdos1135/FiniteStoppingTime.lean`,
  `SylvesterSchur.lean`, `A054656PrimesOccurPartition.lean` concern unrelated
  sets/densities/prime-counting identities. No inspected declaration counts
  occurring largest-factor labels≤X relative to all primes≤X.
- **M09 CV algorithm:** no Poorten/A216227 occurrence; Cox hits are a Cox ring
  or another author. Candidate decidability/certificate hits are finite membership,
  graph adjacency or unrelated OEIS predicates. The actual certificate semantics
  come from selected primary TeX193–226, not the OEIS citation.
- **M16 Sylvester squarefreeness:** no inspected recurrence starting2 with
  next1+s(s−1), or universal squarefreeness assertion. Near hits:
  `Sorry/GroupCount/LandauClassNumber.lean` only informal Sylvester-sequence bound;
  `Sorry/Erdos/SylvesterSchur.lean` is the binomial-divisor theorem;
  `ChuaSupport.lean` proves Chua PREFIX squarefreeness, a different object;
  `A069187PositiveSatisfyCore.lean` has isolated Squarefree(s²+1), not this orbit.
  Sylvester and A000946 agree only through their first4values; at the fifth,
  Sylvester1807=13·139 versus largest label139. Polynomial Sylvester matrices
  returned by leandoc are also unrelated.

Thus **four precise source conjectures remain meaningfully new within this
inspected corpus**, while their shared largest-factor object is already accepted.
This is scoped nonduplication evidence, not a literature-wide novelty claim or
an exhaustive theorem-equivalence decision. See `MullinSecondSourceAudit.md` for
source version/hash, full20-row inventory, exact type map and unpaid bridges.
