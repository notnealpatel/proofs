import Sorry.Enumerative.HeimNeuhauserClaims
/-! API and boundary probes for Heim–Neuhauser's partition statements.
The examples check table membership, sorted-pair normalization and index
conventions. They do not evaluate universal source tails or prove the
admitted exception classifications. The printed ordinary n ≥ 25 endpoint
is not asserted here; only its statement and the separate failure predicate
are inspected. -/
set_option autoImplicit false
open Sorry.Enumerative Sorry.Enumerative.CraigPunClaims Sorry.Enumerative.HeimNeuhauserClaims
#check Nat.Partition
#check Nat.Partition.parts
#check Nat.Partition.restricted
#check Fintype.card
#check IsLeast
#check min_le_max
#check min_add_max
#check kRegularCount_eq_p_of_lt
#print HeimNeuhauserBOStatement
#print PrintedOrdinaryLCStatement
#print LogConcavityStabilization
#print corollary_exception_sets
example : RegularFailureRow 2 2 100000 := by norm_num [RegularFailureRow]
example : RegularEqualityRow 2 4 17 := by norm_num [RegularEqualityRow]
example : RegularFailureRow 3 3 13 := by norm_num [RegularFailureRow]
example : RegularEqualityRow 4 2 5 := by norm_num [RegularEqualityRow]
example : RegularFailureRow 5 3 5 := by norm_num [RegularFailureRow]
example : RegularEqualityRow 6 2 6 := by norm_num [RegularEqualityRow]
example : RegularEqualityRow 7 3 5 := by norm_num [RegularEqualityRow]
example : RegularFailureRow 8 2 5 := by norm_num [RegularFailureRow]
example : RegularEqualityRow 9 2 6 := by norm_num [RegularEqualityRow]
example : RegularEqualityRow 10 2 7 := by norm_num [RegularEqualityRow, OrdinaryEqualityRow]
example : ¬ RegularEqualityRow 10 6 2 := by norm_num [RegularEqualityRow, OrdinaryEqualityRow]
example : RegularEqualityRow 10 (min 6 2) (max 6 2) := by norm_num [RegularEqualityRow, OrdinaryEqualityRow]
example : ReportedLCFailureRow 2 32 := by norm_num [ReportedLCFailureRow]
example : ¬ ReportedLCFailureRow 2 33 := by norm_num [ReportedLCFailureRow]
example : ReportedLCFailureRow 29 29 := by norm_num [ReportedLCFailureRow]
example : ¬ ReportedLCFailureRow 30 29 := by norm_num [ReportedLCFailureRow]
example : OrdinaryLCFailure 25 := by norm_num [OrdinaryLCFailure]
example : ¬ OrdinaryLCFailure 26 := by norm_num [OrdinaryLCFailure]
example : ¬ SortedPair 1 2 := by norm_num [SortedPair]
example : ¬ WeakLogConcaveAt p 0 := by simp [WeakLogConcaveAt]
