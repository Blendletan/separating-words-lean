# Failed attacks and witnesses

**PROVED limitation of a shortcut.** A bound on the number of nonzero coefficients per interval does not let one treat the union of two N-separated sets as N-separated. For N≥2, A={0,N} and B={1,N+1} give an opposite sign at 1. The zero of the test polynomial at that early position can amplify its tail by a factor of order N. The bound in separated-moments.md accounts for this factor, including when N grows with n.

**REFUTED.** Local counts plus the starting context suffice to reconstruct every word. At width four the two words 000000010000 and 000000100000 of length twelve agree on the initial context and every outgoing edge count. The differing order of exits at context 0000 distinguishes them. At width one the example 000000000010 versus 000000000100 has a differing stream of length ten. A reconstruction argument needs more information or a restriction on repeated contexts. [Exact enumeration](experiments/context-fibres.out)

**PROVED obstruction.** Optimizing the list of integers in the Xu–Regan recursion cannot improve its leading log-length constant below one. An attempt to reach the Landau scale must change the positive-word combination or exploit more than the two order relations. The cover lower bound does not constrain all permutation identities. [Proof](proofs/order-cover.md)

**REFUTED.** Password lower bounds for universal sink entry imply the same hardness for the weaker condition that AW and BW permute QW. Both lower-bound families have an idempotent B, and W=B(AB)^k works for every such pair. The induced map s↦sAB on QB is a permutation on its cyclic set, which is exactly QW. This is a counterexample to the proposed use of these families, not an upper bound when B is arbitrary. [Derivation](proofs/rank-transfer.md)

**PROVED obstruction.** An unchanged extension of the common-power binary sink estimate to three letters is impossible. Three idempotent letters recognize every prescribed length-(k−1) password having no adjacent repeat. Powering preserves all three transformations and any universal word must contain all those passwords after its runs collapse. [Proof](proofs/sharp-sink.md)

**UNKNOWN.** The logarithmic typical lower bound obtained by extending a long zero run does not furnish a competing word of the same length. The counting lower bound is smaller by a log log n factor; no cancellation of the inserted length has been justified. [Length hypotheses](proofs/sparse-separation.md)
