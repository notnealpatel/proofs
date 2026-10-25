/- ROUND5 integrated import, signature and transitive axiom audit. No proof is added here. -/
import Sorry.Mining.Enumerative.A211480Claims
import Sorry.Mining.Enumerative.A211480Checks
import Sorry.Mining.Enumerative.A211480Lattice
import Sorry.Mining.Enumerative.A211480Support
import Sorry.Mining.Enumerative.A211480Signed

set_option autoImplicit false

#check Mining.Enumerative.A211480.partition_conjecture
#check Mining.Enumerative.A211480Support.threePartCount_eq_coinCount
#check Mining.Enumerative.A211480Lattice.coinCount_add_six
#check Mining.Enumerative.A211480Lattice.coinCount_residue

#print axioms Mining.Enumerative.A211480.signedTriples
#print axioms Mining.Enumerative.A211480.signedTripleCount
#print axioms Mining.Enumerative.A211480.threePartPartitions
#print axioms Mining.Enumerative.A211480.threePartCount
#print axioms Mining.Enumerative.A211480.partition_conjecture
#print axioms Mining.Enumerative.A211480.literalPrintedFormula
#print axioms Mining.Enumerative.A211480.signedTripleCount_zero
#print axioms Mining.Enumerative.A211480.signedTripleCount_one
#print axioms Mining.Enumerative.A211480.literalPrintedFormula_false
#print axioms Mining.Enumerative.A211480Checks.signedTriples_one
#print axioms Mining.Enumerative.A211480Checks.threePartPartitions_zero
#print axioms Mining.Enumerative.A211480Checks.threePartCount_zero
#print axioms Mining.Enumerative.A211480Checks.partition_conjecture_zero
#print axioms Mining.Enumerative.A211480Lattice.coinTriples
#print axioms Mining.Enumerative.A211480Lattice.coinCount
#print axioms Mining.Enumerative.A211480Lattice.mem_coinTriples
#print axioms Mining.Enumerative.A211480Lattice.card_slice
#print axioms Mining.Enumerative.A211480Lattice.card_tail
#print axioms Mining.Enumerative.A211480Lattice.card_decomposition
#print axioms Mining.Enumerative.A211480Lattice.coinCount_add_six
#print axioms Mining.Enumerative.A211480Lattice.coinCount_six_mul_add
#print axioms Mining.Enumerative.A211480Lattice.coinCount_small
#print axioms Mining.Enumerative.A211480Lattice.coinCount_residue
#print axioms Mining.Enumerative.A211480Support.parts_eq_replicate_counts
#print axioms Mining.Enumerative.A211480Support.count_three_pos
#print axioms Mining.Enumerative.A211480Support.count_equation
#print axioms Mining.Enumerative.A211480Support.counts_mem_coinTriples
#print axioms Mining.Enumerative.A211480Support.counts_injective
#print axioms Mining.Enumerative.A211480Support.counts_surjective
#print axioms Mining.Enumerative.A211480Support.card_sup_three_eq_coinCount
#print axioms Mining.Enumerative.A211480Support.threePartCount_eq_coinCount
#print axioms Mining.Enumerative.A211480Signed.badW
#print axioms Mining.Enumerative.A211480Signed.badX
#print axioms Mining.Enumerative.A211480Signed.card_badW
#print axioms Mining.Enumerative.A211480Signed.card_badX
#print axioms Mining.Enumerative.A211480Signed.badW_disjoint_badX
