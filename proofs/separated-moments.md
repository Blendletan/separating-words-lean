# A worst-case upper bound from sparse occurrence positions

**FORMALIZED in Lean 4.** The moment estimate below holds with absolute constant 64. For every $n\ge3$, the complete-DFA consequence holds with $S(n)\le100000\,n^{1/3}(\log n)^2$. The verification record identifies the exact statements, proof differences, and axiom checks. [Verification record](../VERIFICATION.md) · [Moment theorem](../SeparatingStrings/Moments.lean) · [DFA theorem](../SeparatingStrings/DFABound.lean)

**PROVED.** For distinct equal-length binary words of length n, a complete deterministic finite automaton of size O(n^(1/3) (log n)^2) separates the pair. The bound is uniform in the words. Logarithms in this proof are natural.

The occurrence-position reduction and the modular counting automaton are due to Chase. Xu's September 2026 proof obtains logarithmic exponent 7/3 by using a gap at the beginning of a coefficient sequence. We retain the spacing of *both* occurrence sets throughout the sequence. The following polynomial estimate is the step that changes the bound.

## A moment that distinguishes separated sets

Let n≥3 and 1≤N≤n be integers. Call a set of integers N-separated if distinct elements differ by at least N. For distinct N-separated sets A,B ⊆ {0,...,n}, there is a nonnegative integer m such that

    m = O(log n + √(n log n / N)),
    D = ∑_{a∈A} a^m − ∑_{b∈B} b^m ≠ 0.

Use 0^0=1. Subtract common elements, translate the first remaining position to 0, and interchange signs if necessary. We then have coefficients c_t∈{−1,0,1}, with c_0=1; each interval of N consecutive integer positions contains at most two nonzero coefficients. Translation preserves this property, including near the endpoints. We construct a real polynomial R such that ∑ c_t R(t)>0.

Put J=ceil(log(n+1)), T=JN. Let E={a : 0<a<T and c_a≠0}, and r=|E|. Each of the J bins [jN,(j+1)N), 0≤j<J, contains at most two, so r≤2J. Let

    H(t) = ∏_{a∈E} (1−t/a).

If T>n this annihilates every positive support point and R=H works. Suppose T≤n. In the first bin each factor T/a is at most n. In bin j≥1 it is at most J/j. Therefore

    ∏_{a∈E} (T/a) ≤ n² exp(2J).

Indeed ∑_{j=1}^{J−1} log(J/j) ≤ ∫_0^J log(J/x) dx = J. For T≤t≤n this gives |H(t)| ≤ (t/T)^r n² exp(2J).

Let C_s be the Chebyshev polynomial C_s(cos θ)=cos(sθ) and set s=ceil(2√(n/T)). Define the normalized Fejér kernel in the position variable by

    K_s(t) = [1−C_s(1−2t/n)]/[s²(2t/n)].

The numerator is divisible by t. The continuous value K_s(0)=1 follows from C_s'(1)=s², or from the ratio of sines. This is a polynomial of degree s−1. For 0<t≤n its numerator is between 0 and 2. In particular 0≤K_s(t)≤n/(s²t)≤T/(4t).

Take Q=6J and R(t)=H(t)K_s(t)^Q. This equals 1 at zero and vanishes on E. For t≥T, since Q≥r,

    |R(t)| ≤ n² exp(2J) 4^(−Q) (T/t)^(Q−r)
           ≤ n² exp(2J) 4^(−Q).

At most n positive indices remain. Their total absolute contribution is bounded by n³ exp(2J)4^(−6J)<1 because log n≤J and 6 log 4>5. Thus ∑c_t R(t)>0 for all allowable signs and positions. Its degree is at most 2J+6J(s−1)=O(J+√(nJ/N)). The T>n case has degree at most 2J as well.

Composing R with the translation t↦t−min(A△B) and expanding in ordinary powers shows that a power sum of degree no larger than deg R must differ on the original A and B. Otherwise every such real polynomial would have zero signed sum. This proves the moment estimate, including the case where opposite-sign positions are adjacent.

## From the moment to a complete binary DFA

For sufficiently large n take N=ceil(n^(1/3) log n), with 2N≤n. Let j be the first mismatch between the words, indexing from zero. If j<2N, a DFA can count to that position and test its letter in at most j+3 states.

Otherwise let v be the common length-(2N−1) context immediately before the mismatch. At least one of v0,v1 has no period p<N. To see this directly, suppose v0 has period p<N and v1 has period q<N. With ℓ=2N−1, the last letters force v[ℓ−p]=0 and v[ℓ−q]=1. But v has both periods, and v[ℓ−p]=v[ℓ−p−q]=v[ℓ−q]. All three positions are in the common prefix since p+q≤2N−2. This is a contradiction.

Choose such a block w, of length 2N. It occurs at start j−2N+1 in exactly one of the two words. In each word the set of starts of w is N-separated, since overlapping occurrences at positive distance less than N would give a period of that size. Thus these two sets A and B are distinct and satisfy the moment lemma.

For its nonzero integer D, log |D| ≤ (m+1)log(n+1)+O(1). There is a prime p>2N that does not divide D, with

    p = O(N + (m+1)log n).

Indeed multiply |D| by the product of all primes up to 2N, whose log is O(N). A positive integer E omits a prime of size O(1+log E), since the sum of log primes up to z is asymptotic to z. For the chosen N the moment bound gives m=O(n^(1/3)), hence p=O(n^(1/3)log n).

Some residue i modulo p has unequal occurrence counts in A and B as ordinary integers: if every count were equal, the mth moments would agree modulo p. Let Δ≠0 be that count difference. A prime q=O(log n) omits Δ since |Δ|≤n+1. Consequently counting those occurrences modulo q separates the words.

For explicit state accounting, keep the next input position modulo p, a Boolean indicating whether the current candidate has matched so far, and the counter modulo q. At clock i start matching w with the current bit. At clock i+h, modulo p, for 1≤h<2N, continue the match if the bit agrees with w[h]. At its last bit increment the counter on a successful match. At other clocks clear the Boolean. Initialize clock and counter at zero and the Boolean false. Since p>2N the candidate intervals do not overlap. Incomplete candidates contribute zero. All transitions are defined, and accepting the counter value of one word separates the pair. The state count is at most 2pq=O(n^(1/3)(log n)^2). Finitely many small n are absorbed by enlarging the constant.

## Comparison and checks

Chase's construction uses a modular occurrence counter and has bound O(n^(1/3) log^7 n). Xu, Theorem 1 and Proposition 7, gives O(n^(1/3) log^(7/3) n); his polynomial estimate applies to a larger class permitting a dense tail. The estimate here applies to signed differences of two separated sets. With N=n^(1/3)log n it bounds the distinguishing moment by O(n^(1/3)), which suffices for the stated improvement. [Chase](https://arxiv.org/abs/2007.12097) · [Xu](https://arxiv.org/pdf/2609.08191)

Low-error polynomial approximation on discrete supports, including the square-root dependence on log inverse error for symmetric Boolean functions, has earlier precedents. The roots here are placed on the actual near support and the bin product bound permits arbitrary integer positions in each bin. Searches for separated sets, sparse root multiplicity, Fejér kernels, and separating-word bounds located no earlier statement of this DFA bound. The proof establishes the bound independently of its publication priority. [de Wolf](https://arxiv.org/abs/0802.1816) · [Sherstov](https://web.cs.ucla.edu/~sherstov/pdf/algopoly-sicomp.pdf)

Erdélyi studies the dual relationship between endpoint-concentrating polynomials and multiplicity at 1 under coefficient constraints. We use the same moment principle, with a density constraint on the actual locations of the nonzero coefficients. [Erdélyi](https://arxiv.org/abs/1406.2560)

**COMPUTATIONALLY VERIFIED.** The standard-library script evaluated 138 certificates using exact rational arithmetic, including 70 cases with adjacent first support positions and 77 with a nonempty tail. It also examined every pair of distinct binary words of lengths 2–8, for every spacing 1≤N≤min(3,floor(n/2)). Of the 129,618 pair/spacing checks, 13,596 took the modular counting branch and ran both inputs through the complete transition table. These checks exercise the constructions. The inequalities above prove the asymptotic result. [Script](../experiments/separated-moments.py) · [Output](../experiments/separated-moments.out)
