import Enumerative.A211480Claims
import Sorry.Enumerative.A211480Checks
import Enumerative.A211480Lattice
import Enumerative.A211480Support
import Enumerative.A211480Signed

/-!
A211480 integrated signature and transitive dependency diagnostics.

Imports the actual signed/partition definitions, zero-case checks, coin
recurrence/residue proofs, partition bridge and overflow-region supports.
The commands inspect their declarations and axioms; no proof is added here.
The structural theorem is now proved in production `A211480Claims`;
the decomposition and residue arithmetic discharge the formerly unpaid bridges.
-/

set_option autoImplicit false

#check Enumerative.A211480.partition_conjecture
#check Enumerative.A211480Support.threePartCount_eq_coinCount
#check Enumerative.A211480Lattice.coinCount_add_six
#check Enumerative.A211480Lattice.coinCount_residue

#print axioms Enumerative.A211480.signedTriples
#print axioms Enumerative.A211480.signedTripleCount
#print axioms Enumerative.A211480.threePartPartitions
#print axioms Enumerative.A211480.threePartCount
#print axioms Enumerative.A211480.partition_conjecture
#print axioms Enumerative.A211480.literalPrintedFormula
#print axioms Enumerative.A211480.signedTripleCount_zero
#print axioms Enumerative.A211480.signedTripleCount_one
#print axioms Enumerative.A211480.literalPrintedFormula_false
#print axioms Sorry.Enumerative.A211480Checks.signedTriples_one
#print axioms Sorry.Enumerative.A211480Checks.threePartPartitions_zero
#print axioms Sorry.Enumerative.A211480Checks.threePartCount_zero
#print axioms Sorry.Enumerative.A211480Checks.partition_conjecture_zero
#print axioms Enumerative.A211480Lattice.coinTriples
#print axioms Enumerative.A211480Lattice.coinCount
#print axioms Enumerative.A211480Lattice.mem_coinTriples
#print axioms Enumerative.A211480Lattice.card_slice
#print axioms Enumerative.A211480Lattice.card_tail
#print axioms Enumerative.A211480Lattice.card_decomposition
#print axioms Enumerative.A211480Lattice.coinCount_add_six
#print axioms Enumerative.A211480Lattice.coinCount_six_mul_add
#print axioms Enumerative.A211480Lattice.coinCount_small
#print axioms Enumerative.A211480Lattice.coinCount_residue
#print axioms Enumerative.A211480Support.parts_eq_replicate_counts
#print axioms Enumerative.A211480Support.count_three_pos
#print axioms Enumerative.A211480Support.count_equation
#print axioms Enumerative.A211480Support.counts_mem_coinTriples
#print axioms Enumerative.A211480Support.counts_injective
#print axioms Enumerative.A211480Support.counts_surjective
#print axioms Enumerative.A211480Support.card_sup_three_eq_coinCount
#print axioms Enumerative.A211480Support.threePartCount_eq_coinCount
#print axioms Enumerative.A211480Signed.badW
#print axioms Enumerative.A211480Signed.badX
#print axioms Enumerative.A211480Signed.card_badW
#print axioms Enumerative.A211480Signed.card_badX
#print axioms Enumerative.A211480Signed.badW_disjoint_badX

#print axioms Enumerative.A211480Signed.signed_decomposition
#print axioms Enumerative.A211480Arithmetic.coinCount_identity
