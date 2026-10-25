import Sorry.Enumerative.A211480Claims
import Sorry.Enumerative.A211480Checks
import Sorry.Enumerative.A211480Lattice
import Sorry.Enumerative.A211480Support
import Sorry.Enumerative.A211480Signed

/-!
A211480 integrated signature and transitive dependency diagnostics.

Imports the actual signed/partition definitions, zero-case checks, coin
recurrence/residue proofs, partition bridge and overflow-region supports.
The commands inspect their declarations and axioms; no proof is added here.
In particular the admitted structural target remains admitted despite the
independent support lemmas. `A211480Claims` records the unpaid bridges.
-/

set_option autoImplicit false

#check Sorry.Enumerative.A211480.partition_conjecture
#check Sorry.Enumerative.A211480Support.threePartCount_eq_coinCount
#check Sorry.Enumerative.A211480Lattice.coinCount_add_six
#check Sorry.Enumerative.A211480Lattice.coinCount_residue

#print axioms Sorry.Enumerative.A211480.signedTriples
#print axioms Sorry.Enumerative.A211480.signedTripleCount
#print axioms Sorry.Enumerative.A211480.threePartPartitions
#print axioms Sorry.Enumerative.A211480.threePartCount
#print axioms Sorry.Enumerative.A211480.partition_conjecture
#print axioms Sorry.Enumerative.A211480.literalPrintedFormula
#print axioms Sorry.Enumerative.A211480.signedTripleCount_zero
#print axioms Sorry.Enumerative.A211480.signedTripleCount_one
#print axioms Sorry.Enumerative.A211480.literalPrintedFormula_false
#print axioms Sorry.Enumerative.A211480Checks.signedTriples_one
#print axioms Sorry.Enumerative.A211480Checks.threePartPartitions_zero
#print axioms Sorry.Enumerative.A211480Checks.threePartCount_zero
#print axioms Sorry.Enumerative.A211480Checks.partition_conjecture_zero
#print axioms Sorry.Enumerative.A211480Lattice.coinTriples
#print axioms Sorry.Enumerative.A211480Lattice.coinCount
#print axioms Sorry.Enumerative.A211480Lattice.mem_coinTriples
#print axioms Sorry.Enumerative.A211480Lattice.card_slice
#print axioms Sorry.Enumerative.A211480Lattice.card_tail
#print axioms Sorry.Enumerative.A211480Lattice.card_decomposition
#print axioms Sorry.Enumerative.A211480Lattice.coinCount_add_six
#print axioms Sorry.Enumerative.A211480Lattice.coinCount_six_mul_add
#print axioms Sorry.Enumerative.A211480Lattice.coinCount_small
#print axioms Sorry.Enumerative.A211480Lattice.coinCount_residue
#print axioms Sorry.Enumerative.A211480Support.parts_eq_replicate_counts
#print axioms Sorry.Enumerative.A211480Support.count_three_pos
#print axioms Sorry.Enumerative.A211480Support.count_equation
#print axioms Sorry.Enumerative.A211480Support.counts_mem_coinTriples
#print axioms Sorry.Enumerative.A211480Support.counts_injective
#print axioms Sorry.Enumerative.A211480Support.counts_surjective
#print axioms Sorry.Enumerative.A211480Support.card_sup_three_eq_coinCount
#print axioms Sorry.Enumerative.A211480Support.threePartCount_eq_coinCount
#print axioms Sorry.Enumerative.A211480Signed.badW
#print axioms Sorry.Enumerative.A211480Signed.badX
#print axioms Sorry.Enumerative.A211480Signed.card_badW
#print axioms Sorry.Enumerative.A211480Signed.card_badX
#print axioms Sorry.Enumerative.A211480Signed.badW_disjoint_badX
