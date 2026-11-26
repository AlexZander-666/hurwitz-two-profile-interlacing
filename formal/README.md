# Lean proof from the original matching words

The final theorems are [original_interlaces and original_at_neg_one](Hurwitz/FullTableResult.lean). The source-level interface is [the root predicate](Hurwitz/Roots.lean) and [the two original connected normalized sums](Hurwitz/DagCoefficientBridge.lean). [MatchingWords](Hurwitz/MatchingWords.lean) and [WordWeights](Hurwitz/WordWeights.lean) encode transitivity, the one-based ordering and every pre-swap charge. [Charge](Hurwitz/Charge.lean) proves uniqueness of the normalized charges.

The table of original connected words is actually checked in full. Generated certificates below Hurwitz/FullTable establish every arithmetic row and its matching transitions. [Digit recovery](Hurwitz/DagDigits.lean) and the profile-specific modules [32](Hurwitz/FullTableResult32.lean) and [42](Hurwitz/FullTableResult42.lean) identify all 116 coefficients. The exact inequalities in [Signs](Hurwitz/Signs.lean) and the signed factorization in [Rows](Hurwitz/Rows.lean) apply to these actual polynomials.

The complete reproduction command is in [the main README](../README.md). The hand-written audit of the entire result is [FinalAudit.lean](FinalAudit.lean), and the current release's new replay receipt is [the kernel audit](../verification/kernel-audit.txt).
