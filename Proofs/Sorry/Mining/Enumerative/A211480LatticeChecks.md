# A211480 lattice count: verification and semantic audit

## Scope, source, and environment

This support module implements the task's settled mathematical design, not a newly researched claim about an external paper. The design supplied in the assignment is the actual finite class

`P(k) = #{(r,s,t) ∈ ℕ³ : r + 2s + 3t = k}`.

Its exact implementation is `A211480Lattice.lean`, definitions `coinTriples` (lines 16–19) and `coinCount` (line 22), in namespace `Mining.Enumerative.A211480Lattice`. The primary theorem is at lines 111–117 and the residue formula at lines 141–143. The task assigned base was `193fc9784d94cd8194db3b541e9bb58cfba47d63`. Lean toolchain: `leanprover/lean4:v4.33.0-rc1`; mathlib manifest revision: `3edb3c0658f69f197b1e501b1f7623f3f7b3898c`.

No claim here identifies this class with `Nat.Partition`, OEIS, or a source-paper sequence. That independently necessary bridge and its source-version audit are the other writer's responsibility. There is no admitted bridge hidden in this module.

## Source-to-definition mapping

- Size parameter `k` and all three coordinates are natural numbers, including zero.
- A triple is represented exactly as `(r,(s,t)) : ℕ × ℕ × ℕ`.
- The enclosing product of three `range (k+1)` finsets is duplicate-free. The filter retains precisely the required weighted equality.
- `mem_coinTriples` proves that the range bounds impose **no additional restriction**: membership is equivalent to the weighted equation alone. Every coordinate is automatically at most `k`.
- `coinCount` is the cardinality of this actual class; it is not a free sequence parameter or a recurrence definition.
- `k=0` includes the unique triple `(0,(0,0))`. The six small counts, proved by kernel reduction, are `[1,1,2,3,4,5]`.
- The primary theorem quantifies over every natural `k`, including zero: `coinCount (k+6) = coinCount k + k + 6`.
- The residue formula quantifies over every natural `q,r` with `r<6`: `coinCount (6*q+r) = 3*q^2 + (r+3)*q + max r 1`. Thus the constants are exactly the six seeds specified above.

## Proof structure and boundary checks

1. `card_slice (k t) (ht : 3*t ≤ k)` explicitly bijects the fixed-`t` slice with `range ((k-3*t)/2+1)` by `s ↦ (k-3*t-2*s,(s,t))`. The hypothesis prevents truncated subtraction from inventing a nonempty inadmissible slice. The inverse is the second coordinate.
2. `card_tail k` bijects the whole class at `k` with the `t≥2` tail at `k+6` by adding two to `t`. The inverse subtracts two only under the required lower bound.
3. `card_decomposition k` uses `Finset.card_filter_add_card_filter_not` twice. The resulting disjoint pieces are exactly `t=0`, `t=1`, and `t≥2`.
4. At size `k+6`, the first two cardinalities are `⌊(k+6)/2⌋+1` and `⌊(k+3)/2⌋+1`. Presburger arithmetic proves their sum is `k+6`, with no parity or endpoint omission. Together with the tail bijection this proves `coinCount_add_six`.
5. `coinCount_six_mul_add` iterates the established recurrence by induction on `q`; it holds even without restricting `r`. `coinCount_small` checks all six residue seeds. `coinCount_residue` combines these results.

## API discovery and compiler feedback

`leandoc` was available at `/home/exedev/go/bin/leandoc`. Focused concept searches for finite-set cardinality bijections and filter partitions preceded exact queries. Its results are objects with `mode` and `matches`; broad candidate metadata was excessive, so later output was restricted with `jq`.

Exact queried declarations: `Finset.card_bij`, `Finset.card_filter_add_card_filter_not`, `Finset.mem_product`, `Finset.product_eq_sprod`, and `Finset.card_range`. The last had no generated signature; actual `#check` probes in the final module settle its signature. A guessed alternative filter-cardinality name returned a miss and was not treated as evidence of API absence.

The first attempts exposed a real API issue: `Finset.mem_product` rewrites the `×ˢ` form, not the raw `.product` form under `simp only`. Focused inspection of `Mathlib/Data/Finset/Prod.lean` (definitions and lemmas around lines 46–62) identified `Finset.product_eq_sprod`. After inserting this conversion, the whole proof checked. Other local repairs concerned proposition simplification and exact filter rewrites, not changes to the mathematical class or conclusion.

## Checking and trust

Commands run from the assigned workspace:

```sh
lake env lean -DautoImplicit=false Proofs/Sorry/Mining/Enumerative/A211480Lattice.lean
lake build Sorry.Mining.Enumerative.A211480Lattice
```

The first complete recurrence check succeeded: `/tmp/A211480Lattice-check-product-api.log`. The extended residue-formula check succeeded: `/tmp/A211480Lattice-residue.log`. The final module retains the actual API probes, printed meaning-bearing definitions, checked theorem types, and `#print axioms` for **every named theorem**.

All eight named theorems report only `[propext, Classical.choice, Quot.sound]`. None depends on `sorryAx`; no additional axioms, `sorry`, `admit`, `native_decide`, or native evaluation are used. The finite seed proof uses ordinary `decide` and therefore kernel checking. Infinite validity comes from explicit finite bijections and induction, not extrapolation from these seeds.

Final normal Lake build log: `/tmp/A211480Lattice-final-build.log`. **Exit status 0**; `Built Sorry.Mining.Enumerative.A211480Lattice (5.2s)` and `Build completed successfully (8694 jobs)`. No warnings or errors in the final build. The compiled Lean file's SHA-256 is `8c92d7dd15035c520144cd2eb5e6ef9ff504fd540cf0a126b66feae3280c82b4`.
