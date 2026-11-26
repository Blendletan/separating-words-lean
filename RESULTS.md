# Results

## Separated moments — FORMALIZED

Lean 4.24.0 with pinned Mathlib proves the moment estimate with absolute constant 64 on the whole stated domain. The checked polynomial certificate includes explicit roots, the normalized Chebyshev quotient and strict sign domination. The axiom audit of the final declaration contains only `propext`, `Classical.choice` and `Quot.sound`. [Theorem](SeparatingStrings/Moments.lean) · [Quantifiers](SeparatingStrings/Statement.lean) · [Verification record](VERIFICATION.md)

## A smaller general upper bound — FORMALIZED

Lean proves $S(n)\le100000\,n^{1/3}(\log n)^2$ for every $n\ge3$ and the corresponding big-O statement at infinity. Separate declarations construct a complete DFA for each pair and characterize the maximum of the minimum state counts. [DFA bound](SeparatingStrings/DFABound.lean) · [Extremum](SeparatingStrings/WorstCase.lean)

For all distinct equal-length binary words of length n, a complete DFA with O(n^(1/3) (log n)^2) states separates them. This improves the logarithmic exponent in Xu's September 2026 bound from 7/3 to 2. The factor n^(1/3) remains. The principal estimate gives distinct N-separated sets in {0,...,n} unequal power sums at some degree O(log n+√(n log n/N)). Prescribed roots remove the few nearby nonzero coefficients and a normalized Fejér kernel controls the tail. Two independent reviews checked the estimate, the shift back to integer moments, and the complete DFA. [Full proof](proofs/separated-moments.md) · [Xu's theorem](https://arxiv.org/pdf/2609.08191)

## A reduction for the worst-case problem — PROVED

Let b_T(k) and b_S(k) be the least one-side lengths of nontrivial balanced positive binary identities on, respectively, all transformations and all permutations of k points. A balanced pair has the same count of each letter on the two sides. Then

    b_S(k) ≤ b_T(k) ≤ b_S(k) exp(O(√(k log k))).

Consequently S(n) = Ω((log n)^2/log log n) for all sufficiently large lengths if and only if the identical lower-bound statement holds for permutation automata. Both statements are **UNKNOWN**. The reduction removes the extra factor √(log k) in the exponent of the overhead in the November transfer. The improvement reaches the scale singled out in Xu–Regan §5.1. A common power kills small cycle factors; balancing that power against the number of surviving cycles is essential. [Proof, identity-to-separation inversion and source comparison](proofs/rank-transfer.md)

## Sharp preprocessing costs — PROVED

For fixed alphabet size d, let F_d(k) be the minimum L|R| such that R sends every state into a terminal strongly connected component after each of d arbitrary k-state maps is raised to L. The same L and R must work for all tuples. We obtained

    log F_2(k) = (√2+o(1))√(k log k),
    log F_d(k) = k log(d−1)+o(k) for d ≥ 3.

The binary upper bound uses the intersection sizes of consecutive cycles on a shortest path. The matching examples turn powers of the permutation letter into a string of digits and require that string to contain a specified password. With three letters, idempotent transformations can recognize exponentially many patterns even after repetitions of a letter are collapsed. For the separate task of obtaining minimum rank on each sink, the optimized log cost is Θ(√(k log k)) when one original letter is a permutation. Its leading constant is **UNKNOWN**. The proofs place no lower bound on the minimum length of an arbitrary transformation identity. [Arbitrary alphabet proof](proofs/sharp-sink.md) · [Binary lower bounds and rank construction](proofs/rank-transfer.md)

## Cost of a permutation-order cover — PROVED

Let B(k,r) minimize max_i log d_i over at most r positive integers such that every degree-k permutation order divides some d_i. For h=log r → ∞ with h² log k=o(k), we proved B(k,r)~k/h. In particular the best possible log length in the particular Xu–Regan sequential recursion is (1+o(1))k/log k, allowing arbitrary covers and enumerations. The converse samples disjoint prime cycles across many intervals at different densities. It already works for squarefree orders. The proof includes a stronger obstruction at h of order √(k/log k) and a distinct-run-length requirement for certificates in free products of cyclic groups. [Proof and precise range](proofs/order-cover.md)

## Separating one random word from every competitor — PROVED

For a uniform binary word U of length n and fixed c>0, with probability at least 1−n^(−c)/2 for all sufficiently large n, every finite v≠U has a complete DFA separator of size at most ceil((2+c) log₂ n)+2. The DFA may depend on both words. The length-L factors of a typical U are distinct for L=ceil((2+c)log₂ n); its length-(L+1) factors therefore form a directed simple path. Every different v differs on presence of at least one such factor, which one L+2-state DFA recognizes. This combines classical ingredients and improves Bathie's stated O(log^(7/3) n polyloglog n) estimate.

With equal-length competitors the random-word worst case exceeds floor(ln n/ln ln n) except with probability 2^(−n+o(n)). With competitors of length up to n+n^α for any fixed α>0 the typical order is Θ(log n). Another result permits h adversarial edits to the first random word: with high probability O(h+log n) states suffice uniformly after any h insertions, deletions or substitutions. [Proofs, exact constants and literature antecedents](proofs/sparse-separation.md)

## Computational evidence

**COMPUTATIONALLY VERIFIED.** Outputs contain finite checks only. Each proof above has an argument independent of the test ranges.

- Degree 2–4 orbit graphs and 147,600 ternary password/word cases; all 9,261 three-letter tuples in degree 3 whose letters individually reach their cyclic sets in one step. [Script](experiments/orbit-sinks.py) · [Output](experiments/orbit-sinks.out)
- 138 exact rational tests of the moment certificate; 129,618 word-pair/spacing checks, including 13,596 complete modular DFA simulations. [Script](experiments/separated-moments.py) · [Output](experiments/separated-moments.out)
- 270,268 binary password/word cases and 231,363 tests of a pair of states in the strongly connected witnesses. [Script](experiments/rank_password.py) · [Output](experiments/rank_password.out)
- Exact order covers for degrees 4–16 at four list sizes, 39,058 checks on pairs equal in free products, and 7,770 exact hypergeometric inequalities. [Script](experiments/order_cover.py) · [Output](experiments/order_cover.out)
- 1,612,716 small factor-spectrum checks, plus separate robustness, edit and endpoint-class tests. [Script](experiments/sparse-spectrum.py) · [Spectrum](experiments/sparse-spectrum.out) · [Edits](experiments/sparse-edits.out)
- At degree 3 with no powering, the shortest universal W such that both 0W and 1W permute the image of W has length 8. One witness is 00010111. With the first generator required to be a permutation, length 4 suffices and is optimal, witnessed by 1011. [Script](experiments/permutation-image.py) · [Output](experiments/permutation-image.out)

The formalization covers the separated-set moment theorem and the complete-DFA upper bound. Other claims have the mathematical proofs or finite checks indicated above. External peer review and publication priority remain open.
