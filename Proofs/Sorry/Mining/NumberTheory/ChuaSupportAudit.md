# Round 2 B: Chua prefix invariants and exact subset bridge

## Result and scope

**22 new support theorems, all successfully Lean-checked and transitively free of
`sorryAx`.** The file `ChuaSupport.lean` imports the existing
`Sorry.Mining.NumberTheory.EuclidMullin`, uses namespace `EuclidMullinClaims`, and
sets `autoImplicit false`. It introduces **no definitions, axioms, admissions,
stand-in recurrence, or source-conjecture hypotheses**.

Only new files under `Proofs/Sorry/Mining/NumberTheory/` were written. In particular,
`EuclidMullin.lean`, the manifest, root build files, and existing audits are unchanged.
The parent owns the cumulative ledger. No descendants were spawned. No paper was
fetched; the source/version and source interpretation are inherited from the existing
`EuclidMullin.lean`, `LeanAudit.md`, and `SemanticReview.md`: Booker,
*A variant of the Euclid–Mullin sequence containing every prime*,
arXiv:1605.08929v1 (2016), Introduction paragraph 5.

## Objects and exact mathematical argument

The objects are the **existing** definitions:

```lean
def factorProduct (N : ℕ) : ℕ :=
  N.divisors.prod (fun d => d + N / d)
def chuaProduct : ℕ → ℕ
  | 0 => 1
  | n + 1 => chuaProduct n * Nat.minFac (factorProduct (chuaProduct n))
def chua (n : ℕ) : ℕ := Nat.minFac (factorProduct (chuaProduct n))
```

Lean index `0` is source term `p₁`; `chuaProduct n` contains exactly the indices
in `Finset.range n`. The existing proved `chuaProduct_pos`, `chua_prime`,
`one_lt_factorProduct`, and `chuaProduct_eq_prod_range` establish positivity,
primality, safety of `Nat.minFac`, and the correct prefix interpretation. None
of the five admitted source conjectures is used.

The new load-bearing argument is this. Suppose `N` is squarefree, `p` is prime,
`p ∣ N`, and `d ∣ N`. Since `d * (N / d) = N`, the prime `p` divides `d` or
`N / d`. If it also divided `d + N / d`, it would divide both summands, so
`p * p ∣ N`, contradicting squarefreeness. A prime dividing a finite product
divides one of its factors, so `N` is coprime to `factorProduct N`. Thus the
actual next Chua prime is new and multiplying it into the actual state
preserves squarefreeness. Induction starts at the genuine empty state `1`.
Earlier terms divide later prefixes; freshness therefore gives injectivity.

For the bridge, every divisor `d` of a squarefree `N` is the product of
`d.primeFactors`, which is a subset of `N.primeFactors`. Conversely every such
subset product divides `N`. The actual state's prime-factor set equals the
image of its earlier indices under `chua`. Injectivity makes this a faithful
indexed-subset representation, not a multiset surrogate. Taking prime-factor
sets proves subset-product injectivity, hence uniqueness. Finally
`prod (range n \ s) * prod s = chuaProduct n` and `prod s > 0` justify exact
natural division by `prod s`.

## Complete declaration inventory (22)

| # | Declaration | Conclusion |
|---|---|---|
| 1 | `prime_not_dvd_divisor_sum` | An old prime cannot divide `d + N/d` for squarefree `N` and `d ∣ N`. |
| 2 | `prime_not_dvd_factorProduct` | An old prime cannot divide the complete factor product. |
| 3 | `coprime_factorProduct` | A squarefree `N` is coprime to `factorProduct N`. |
| 4 | `chuaProduct_succ` | Actual successor state is `chuaProduct n * chua n`. |
| 5 | `chuaProduct_squarefree` | Every actual prefix state is squarefree, including `n=0`. |
| 6 | `chua_not_dvd_prefix` | The actual next prime does not divide the earlier prefix. |
| 7 | `chua_dvd_prefix` | Every earlier term divides the prefix containing it. |
| 8 | `chua_ne_of_lt` | Earlier and later terms are unequal. |
| 9 | `chua_injective` | The actual deterministic sequence is injective. |
| 10 | `squarefree_mem_divisors_iff_subset_product` | Generic squarefree divisor/subset-product image equality. |
| 11 | `chua_primeFactors_prod` | Any finite collection of Chua terms has precisely those terms as prime factors. |
| 12 | `chuaProduct_primeFactors` | Prefix prime factors equal the image of precisely the earlier indices. |
| 13 | `chua_subset_product_injective` | Different finite index subsets have different products. |
| 14 | `chua_subset_product_pos` | All subset products are positive, including the empty product. |
| 15 | `chua_mem_divisors_iff_subset_product` | All actual prefix divisors correspond to earlier-index subset products. |
| 16 | `chua_mem_divisors_iff_unique_subset_product` | Each divisor has exactly one such subset representation. |
| 17 | `chua_complement_product` | Complement product is exactly `chuaProduct n / s.prod chua`. |
| 18 | `chua_subset_product_boundaries` | Empty/full products and division by `1`/the full state have the expected values. |
| 19 | `factorProduct_chua_eq_subset_product` | Exact equality of the divisor factor product and the product over all index subsets. |
| 20 | `chua_dvd_subset_choice` | The actual selected prime divides at least one permitted subset sum. |
| 21 | `chua_le_prime_dvd_subset_choice` | It is no larger than every prime dividing any permitted subset sum. |
| 22 | `chua_zero` | The actual forced initial prime is `2`, independently of admitted C4. |

All names above are in namespace `EuclidMullinClaims`.

## Precise bridge signatures and boundary conventions

```lean
chua_mem_divisors_iff_unique_subset_product (n d : ℕ) :
  d ∈ (chuaProduct n).divisors ↔
    ∃! s : Finset ℕ, s ⊆ Finset.range n ∧ s.prod chua = d

chua_complement_product (n : ℕ) {s : Finset ℕ}
    (hs : s ⊆ Finset.range n) :
  ((Finset.range n) \ s).prod chua = chuaProduct n / s.prod chua

factorProduct_chua_eq_subset_product (n : ℕ) :
  factorProduct (chuaProduct n) =
    ((Finset.range n).powerset).prod
      (fun s => s.prod chua + ((Finset.range n) \ s).prod chua)
```

`Nat.divisors` means **all positive divisors**, not proper divisors. The state
is proved positive, so its divisor set includes `1` and the full state. There is
no nonempty/proper-subset restriction. At `n=0` the sole subset is empty, its
product and complement product are both `1`, and the sole factor is `2`.
For later states complementary subsets can yield equal *sums*. Both factors
are retained with their correct multiplicities: theorem 19 proves equality of
the entire products, not just equality of factor sets or least prime factors.
Distinctness is established before reindexing the product. Division is exact,
not an unexamined use of truncated natural division.

Theorem 20 plus theorem 21 says that this same actual deterministic next term
is the global least available prime across every subset choice; it is not merely
a prime obtained by minimizing inside a prechosen subset. These statements do
not assert coverage of every prime or replace a deterministic orbit by an
existential branching path.

## API discovery and execution evidence

`leandoc` was found at `/home/exedev/go/bin/leandoc`.
`leandoc --help` returned JSON `{"mode":"miss","matches":[]}` rather than help,
so availability was established by actual useful queries, not by assuming a CLI.

- Concept query `leandoc 'squarefree coprime divisor quotient'` returned
  `mode: search` and relevant signatures including
  `Nat.coprime_of_squarefree_mul` and `Nat.squarefree_mul_iff`.
- Concept query `leandoc 'divisor product subset primes'` returned search results;
  focused inspection then used `Mathlib/Data/Nat/Squarefree.lean` and
  `Mathlib/Data/Finset/Image.lean` only.
- Exact queries successfully returned signatures/bodies for
  `Nat.coprime_of_squarefree_mul`, `Nat.squarefree_mul_iff`,
  `Nat.primeFactors_prod`, `Nat.primeFactors_mono`,
  `Nat.prod_primeFactors_sdiff_of_squarefree`,
  `Squarefree.squarefree_of_dvd`, `Finset.prod_image`,
  `Finset.image_injective`, `Finset.prod_bij`,
  `Nat.div_eq_of_eq_mul_left`, and `Prime.dvd_finsetProd_iff`.
- Empty/miss results for guessed `Squarefree.mul`,
  `Nat.Prime.dvd_finset_prod_iff`, `Finset.exists_subset_image_iff`, and
  `Squarefree.of_dvd` were **not** treated as nonexistence evidence.
  Compiler probes/source inspection supplied the actual APIs. The deprecated
  `Prime.dvd_finset_prod_iff` found during discovery was replaced by the current
  `Prime.dvd_finsetProd_iff` in the final proof.

`ChuaProbe.lean` actually checks the exact Mathlib APIs, prints the three imported
meaning-bearing definitions, and checks all 22 complete elaborated support
signatures. Its successful final output is preserved in `ChuaProbe.log`.
Early iterations exposed two local proof-engineering issues (a lambda-shaped
rewrite hypothesis and a positivity fact rewritten away by `simp`); both were
repaired, and the final log has neither errors nor warnings.

Environment:

```text
Lean (version 4.33.0-rc1, x86_64-unknown-linux-gnu,
commit 62eed1db4d67327ec8120be05f1a1b0847d74561, Release)
```

Exact commands, run from the assigned workspace root:

```sh
lake env lean -DautoImplicit=false \
  -o Proofs/Sorry/Mining/NumberTheory/EuclidMullin.olean \
  Proofs/Sorry/Mining/NumberTheory/EuclidMullin.lean \
  > Proofs/Sorry/Mining/NumberTheory/ChuaBaseCompile.log 2>&1

lake env bash -c 'LEAN_PATH=Proofs:$LEAN_PATH lean -DautoImplicit=false -o Proofs/Sorry/Mining/NumberTheory/ChuaSupport.olean Proofs/Sorry/Mining/NumberTheory/ChuaSupport.lean' \
  > Proofs/Sorry/Mining/NumberTheory/ChuaSupportCompile.log 2>&1

lake env bash -c 'LEAN_PATH=Proofs:$LEAN_PATH lean -DautoImplicit=false Proofs/Sorry/Mining/NumberTheory/ChuaProbe.lean' \
  > Proofs/Sorry/Mining/NumberTheory/ChuaProbe.log 2>&1
```

All three final commands **exited 0**. Long checks were managed with `tool_task`
with 600-second bounds, not unbounded foreground jobs. The base compile emits
its five already-existing intentional admission warnings; the new support and
probe final compiles emit **no warnings or errors**. Explicit `-o` outputs and
`LEAN_PATH=Proofs:$LEAN_PATH` avoid root build edits. Generated `.olean` files
were used for these checks and then removed; the commands above regenerate them.

## Axiom audit

`ChuaSupport.lean` contains `#print axioms` for **every one of its 22 theorems**.
The complete exact final output is in `ChuaSupportCompile.log`. Every declaration
reports precisely the ordinary foundations:

```text
[propext, Classical.choice, Quot.sound]
```

In particular, **none reports `sorryAx`**, even transitively. This is important
because the imported source inventory deliberately contains five admitted source
claims. Importing those declarations does not make them dependencies of these
proofs. No `native_decide`, external computation axiom, custom axiom, or enlarged
trust mechanism is used. `norm_num` for the initial value produces an ordinary
kernel-checked proof. Compilation, faithful signatures, and proof-dependency
audit were all checked separately.

## Sage diagnostics and computational status

No finite experiment is offered as evidence for the universal results: they are
Lean proofs. Availability was nevertheless established, rather than inferred
from documentation:

```sh
/opt/sage-10.9/bin/python -c 'import sys; import sage.all as S; from sage.env import SAGE_VERSION; print("python",sys.executable); print("Sage",SAGE_VERSION); print("import sage.all: OK"); print("Integer(1).divisors()",S.Integer(1).divisors())'
SAGEDOC_PYTHON=/opt/sage-10.9/bin/python sagedoc Integer
```

The diagnostic exited 0, reported Python `/opt/sage-10.9/bin/python`, Sage `10.9`,
`import sage.all: OK`, and `Integer(1).divisors() [1]`. `sagedoc Integer` returned
`mode: exact` for public export `sage.rings.integer.Integer`; the explicit
`SAGEDOC_PYTHON` was set. The retained concise result is
`ChuaSageDiagnostic.log`. This is an availability/boundary diagnostic, **not** a
recurrence experiment, primality certificate, or computational proof claim.

## Remaining obligations / nonclaims

There is **no blocked clause** in the assigned prefix-squarefreeness,
distinctness, or exact divisor/subset/complement bridge. The bridge is proved,
including uniqueness, positivity, empty/full cases, product multiplicities, and
global least-prime behavior. This batch does not prove any of the five admitted
source conjectures, the quadratic-character conjecture, or any new claim about
the separately owned source/graph work. Those remain at their existing statuses;
no admission was removed or silently weakened.
