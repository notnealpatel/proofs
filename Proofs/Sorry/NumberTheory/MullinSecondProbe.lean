import Sorry.NumberTheory.MullinSecondClaims

/-!
# Second-sequence representation probes

Inspects `jacobiSym`, `ComputablePred`, the reused largest-factor orbit, and the actual
CV candidate/parity/certificate definitions for Booker, arXiv:1107.3318v2, §3. It also
checks the four admitted target signatures and the two polarity-free computability
propositions. Successful elaboration is not certificate soundness, equivalence with
`𝔽₂` linear algebra, an effective membership algorithm, or proof of eventual exclusion.
Those bridges remain obligations described in `MullinSecondClaims`.
-/

set_option autoImplicit false
#check jacobiSym
#check ComputablePred
#print ComputablePred
#check EuclidMullinGraphClaims.rightmostNode
#check EuclidMullinGraphClaims.largestPrimeFactor_spec
#print MullinSecondClaims.largestTerm
#print MullinSecondClaims.cvCandidates
#print MullinSecondClaims.cvParityConsistent
#print MullinSecondClaims.cvExclusionCertificate
#check MullinSecondClaims.infinitely_many_descents
#check MullinSecondClaims.cv_method_eventually_excludes_every_omitted_prime
#check MullinSecondClaims.largest_range_has_prime_density_zero
#check MullinSecondClaims.all_sylvester_numbers_squarefree
#check MullinSecondClaims.firstMembershipIsRecursive
#check MullinSecondClaims.secondMembershipIsRecursive
