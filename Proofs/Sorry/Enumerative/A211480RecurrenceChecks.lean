import Sorry.Enumerative.A211480AxiomChecks
import Sorry.Enumerative.A211480Recurrence

/-!
A211480 recurrence signature and dependency diagnostics.

Extends `A211480AxiomChecks` with inspection of Barker's full-domain admitted
recurrence, including its integer casts and n ≥ 5 guard. Printing its type
and axioms checks what was stated, not a proof of the recurrence.
-/

set_option autoImplicit false

#check Int.ofNat
#check Sorry.Enumerative.A211480.barker_recurrence
#print Sorry.Enumerative.A211480.barker_recurrence
#print axioms Sorry.Enumerative.A211480.barker_recurrence
