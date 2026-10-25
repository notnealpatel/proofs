# Round 3 graph structural support audit

## Scope, objects, and status

New artifacts only: `GraphSupport.lean`, `GraphSupportAudit.md`,
`GraphSupportCompile.log`, `GraphSupportProbe.lean`, `GraphSupportProbe.log`, all in
`Proofs/Sorry/Mining/NumberTheory/`. No manifest change and no descendant dispatched.
Read `Round2Outcome.md`, `GraphClaims.lean`, and `GraphLeanAudit.md` before proving.
No new primary-source selection or conjecture proof is claimed.

`GraphSupport.lean` imports the accepted
`Sorry.Mining.NumberTheory.GraphClaims`, in namespace `EuclidMullinGraphClaims`.
It introduces **no new definitions, axioms, conjecture hypotheses, or admissions**.
It uses exactly the accepted recursive `edgePath`, endpoint `n * P.prod`, positive
empty-path convention, `reachable`, `primeTuple`, and node-valued finite levels.
Roots, labels, and endpoints are natural numbers; lengths count edges. Seeds are
not required to be prime or squarefree. Legality itself gives root positivity.
The empty product is 1. No totalized factor, division, or subtraction operation is
used in these supports.

**Result:** 15 named support theorems, all compiled, all transitively `sorryAx`-free.
Three additional anonymous compiler-test examples check conventions, not universal
source conjectures. The optional equal-endpoint goal is fully completed, including
permutation of labels by prime-factor uniqueness. There is no blocker for this
assigned support scope.

## Exact semantic map and proof argument

The complete elaborated signatures of all 15 declarations are retained in
`GraphSupportProbe.log`; all parameters below are explicit in the source.

| Name | Actual conclusion and load-bearing proof |
|---|---|
| `edgePath_prime` | `edgePath n P → ∀ p ∈ P, Nat.Prime p`. Induction on the actual ordered list and recursive path state. |
| `edgePath_coprime_prod` | `edgePath n P → Nat.Coprime n P.prod`. At a cons, `p ∣ n+1` makes `n` coprime to `p`; the tail product is coprime to `n*p` by induction, hence to `n`. Multiply these coprimalities. |
| `edgePath_label_coprime_root` | For `p ∈ P`, `Nat.Coprime p n`, by label divisibility of the list product. |
| `edgePath_label_not_dvd_root` | For `p ∈ P`, `¬ p ∣ n`, using primality and the preceding coprimality. |
| `edgePath_nodup` | `P.Nodup`. A repeated first label in the tail would both divide the tail seed `n*p` and be forbidden from dividing it. |
| `edgePath_primeTuple` | The actual path list satisfies the accepted `primeTuple P`, not an invented substitute. |
| `edgePath_get_injective` | `Function.Injective P.get`, so unequal finite index positions have distinct prime labels. |
| `root_dvd_endpoint` | `n ∣ endpoint n P` for every list, with no legality hypothesis needed. |
| `reachable_root_dvd` | `reachable n m → n ∣ m`, by the actual witness list. |
| `reachable_seed_prime_not_dvd_succ` | `reachable n m → Nat.Prime p → p ∣ n → ¬ p ∣ m+1`. Otherwise the prime divides both `m` and `m+1`, hence 1. |
| `edgePath_prod_eq_of_endpoint_eq` | A legal `P` from `n` and equality `endpoint n P = endpoint n Q` imply `P.prod = Q.prod`. Cancel the common positive seed; legality of `Q` is not needed for this arithmetic step. |
| `edgePath_perm_of_endpoint_eq` | If both lists are legal from the **same** `n` and have equal endpoints, `P.Perm Q`, by the preceding cancellation and `perm_of_prod_eq_prod` applied to genuine prime labels. |
| `edgePath_length_eq_of_endpoint_eq` | Under those same hypotheses, `P.length = Q.length`, by permutation. No endpoint collision can change depth. |
| `edgePath_length_eq_of_mem_level` | A legal root-1 path with endpoint in `level k` has length `k`, using accepted `mem_level_iff` and equal-endpoint length. |
| `level_disjoint` | For `i ≠ j`, `Disjoint (level i) (level j)`. A shared node would admit the same root-1 depth at both levels. |

Seed scope is deliberate: seed prime divisors can never be subsequent edge labels,
including at the starting node. No implication from a nonempty-seed covering path
to all-prime edge coverage in `G_1` is claimed. Theorems range over **every** legal
finite path, not existence of some chosen branch. They do not assume coverage.

Permutation here means equality of the prime multiset, **not** equality of ordered
paths, and does **not** prove `equivalentTuples P Q`: that accepted predicate also
requires equality of the entire positive legal-root sets. No CRT/root-set converse,
bounded-list enumeration completeness, irreducible-pair classification, or admitted
unique-path/infinitude/asymptotic source assertion is settled by this module.
`level_disjoint` concerns node membership, not the number of paths to a node.

## API discovery and exact compiler diagnostics

`command -v leandoc` returned `/home/exedev/go/bin/leandoc`. `leandoc --help`
returned a JSON miss (it is not evidence of missing tooling). Concept searches
were available but noisy; the broader initial search spilled output, which was
inspected from its returned file rather than rerun. A narrower `prime product`
concept search found `perm_of_prod_eq_prod` and `Prime.dvd_prod_iff`. Follow-up
exact queries and focused source inspection of
`Mathlib/Data/List/Prime.lean` confirmed the factor-uniqueness argument. Its exact
metadata signature is truncated, so the actual source and compiler signature,
including `[Subsingleton Mˣ]`, were checked; the instance exists at `M = ℕ`.
`Nat.prime_iff` bridges `Nat.Prime` to the generic `Prime` expected there.

Final retained diagnostics in `GraphSupportProbe.log` include exact leandoc JSON
for `Nat.Coprime.of_dvd_right`, `List.nodup_iff_injective_get`, and
`perm_of_prod_eq_prod`, followed by **36 successful compiler `#check` commands**,
three object `#print` commands, all 15 support signatures, and three example proofs.
The examples reject `edgePath 0 []`, verify `edgePath 1 [2,3,7]`, and verify the
squareful-seed example `edgePath 4 [5]` with ordinary kernel-checked `norm_num`.

An early API-probe pass failed on nonexistent `List.Nodup.get_injective`.
The exact `List.nodup_iff_injective_get` query supplied its replacement; the final
probe is clean. Compiler binder inspection also established the needed orientation
of `Nat.dvd_add_iff_right`: `p ∣ 1 ↔ p ∣ m+1` when `p ∣ m`. No failed probe was
accepted as successful evidence. The first support compilation and the final
support compilation both exited 0. Final logs supersede development logs.

## Executed final checks, commands, and trust

Lean **4.33.0-rc1**, commit `62eed1db4d67327ec8120be05f1a1b0847d74561`, Release,
x86_64-unknown-linux-gnu. `autoImplicit=false` in both new Lean files and every
compile command. Bounded task `graph-support-final-compile`, timeout 600 seconds,
completed **exit 0**. The actual successful compiler invocations, in order, were:

```bash
D=Proofs/Sorry/Mining/NumberTheory
lake env lean -DautoImplicit=false \
  -o "$D/EuclidMullin.olean" "$D/EuclidMullin.lean" \
  >> "$D/GraphSupportCompile.log" 2>&1
lake env bash -c 'LEAN_PATH=Proofs:$LEAN_PATH lean -DautoImplicit=false -o Proofs/Sorry/Mining/NumberTheory/GraphClaims.olean Proofs/Sorry/Mining/NumberTheory/GraphClaims.lean' \
  >> "$D/GraphSupportCompile.log" 2>&1
lake env bash -c 'LEAN_PATH=Proofs:$LEAN_PATH lean -DautoImplicit=false -o Proofs/Sorry/Mining/NumberTheory/GraphSupport.olean Proofs/Sorry/Mining/NumberTheory/GraphSupport.lean' \
  >> "$D/GraphSupportCompile.log" 2>&1
command -v leandoc >> "$D/GraphSupportProbe.log"
leandoc Nat.Coprime.of_dvd_right >> "$D/GraphSupportProbe.log"
leandoc List.nodup_iff_injective_get >> "$D/GraphSupportProbe.log"
leandoc perm_of_prod_eq_prod >> "$D/GraphSupportProbe.log"
lake env lean --version >> "$D/GraphSupportProbe.log"
lake env bash -c 'LEAN_PATH=Proofs:$LEAN_PATH lean -DautoImplicit=false Proofs/Sorry/Mining/NumberTheory/GraphSupportProbe.lean' \
  >> "$D/GraphSupportProbe.log" 2>&1
rm "$D/EuclidMullin.olean" "$D/GraphClaims.olean" "$D/GraphSupport.olean"
```

The task joined these commands with success-dependent `&&`, initialized the two
logs before appending, and printed section/exit-0/cleanup markers. It did not use a
pipeline that could hide a compiler failure. All generated oleans were confined to
this NumberTheory subtree and removed after the successful final probe. Both final
logs were read completely. No Lean source was edited after the final compilation.

| Final log layer | Warnings | Named axiom reports |
|---|---:|---:|
| Accepted `EuclidMullin.lean` rebuilt | 5 intentional admissions | 16 |
| Accepted `GraphClaims.lean` rebuilt | 17 intentional admissions | 30 |
| New `GraphSupport.lean` | **0** | **15** |
| New `GraphSupportProbe.lean` | **0** | 36 type checks; no axiom-report commands |

The combined compile log has 61 named reports: 22 accepted admissions with
`sorryAx`, and 39 completed supports without it, of which **15 are new here**.
Every new claimed support has an in-file `#print axioms` and an inspected raw report.
Among the 15 new reports: one has no axioms (`root_dvd_endpoint`); three use only
`propext`; three use `propext, Quot.sound`; eight use
`propext, Classical.choice, Quot.sound`. None uses `sorryAx` or an enlarged trust
mechanism. No `native_decide`, new axiom, external certificate, or conjecture
hypothesis is used. Imports containing admissions do not make these transitive
reports depend on them. There are zero final errors.

A read-only byte comparison against exact assigned base
`717ac364c4ec1877ea21c1cd3777f1f8dce4541e`, using
`jj --ignore-working-copy file list -r BASE Proofs/Sorry/Mining/NumberTheory` and
`jj --ignore-working-copy file show -r BASE PATH`, confirmed all **31 accepted
NumberTheory files byte-for-byte unchanged**, including the manifest. Dependency
source SHA256 values:

- `EuclidMullin.lean`: `9db78b3a8c3b2ff01c5f57606dc0efe236c5bdc3ba8df5991eb3b46f7d4f4fe6`
- `GraphClaims.lean`: `baec93dc5d5bf9154f8db40bbcd3fa7e918c598fb3e453a320b5ebbf8d283975`

No source conjecture is proved and no ledger status/count is changed by this lane.
