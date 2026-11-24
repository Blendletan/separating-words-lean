# Separating words

2026-11-23. For distinct binary words x and y of the same length n, s(x,y) is the minimum number of states of a complete DFA accepting exactly one. Determine the growth of S(n) = max { s(x,y) : x,y ∈ {0,1}^n, x ≠ y }.

**Principal theorem — PROVED.** S(n)=O(n^(1/3) (log n)^2) for complete binary DFAs. An explicit polynomial test distinguishes the occurrence-position sets by a smaller moment than the one used in Xu's September 2026 O(n^(1/3) (log n)^(7/3)) bound. See [the proof](proofs/separated-moments.md) and [finite checks](experiments/separated-moments.out). Two independent mathematical checks found no gap. Priority is unconfirmed; no formalization or external peer review.

Dumitru withdrew the different claim O((log n)^2). The November Howe–Huffman–Kohlmeyer–Kruer proof yields (1−o(1)) log n log log n using a positive symmetric-group identity. This investigation checked its powering, sink, rank, encoding and padding arguments and independently recovered the needed leading bound on the permutation identity. The order of growth of S(n) remains open.

**Research results.** At the scale Ω((log n)^2/log log n), the worst-case lower-bound problems for permutation automata and complete DFAs are equivalent. A balanced permutation identity of length b lifts at cost b exp(O(√(k log k))) in degree k. The common-power sink-entry cost for two arbitrary maps has log asymptotic √(2k log k); for fixed alphabet size d≥3 it has log asymptotic k log(d−1). An order-cover theorem fixes the optimal leading constant for the Xu–Regan construction. A separate half-adversarial theorem gives O(log n) states with high probability. See RESULTS.md for scope and proofs.

Next executable action for a follow-on investigation: enumerate pairs of N-separated occurrence sets by moment signatures for fixed n,N, record pairs agreeing on the highest observed number of initial moments, then inspect the distances between opposite-sign neighbors in each pair. This tests where the remaining logarithmic loss in the moment estimate is needed. Degree-4 work on the permutation-image question already rules out unpowered words of length ≤12. All experiments use standard-library Python.
