# Logarithmic complete-DFA separation against an adaptive second word

**PROVED.** Write F_j(w) for the set of all contiguous length-j factors
of the binary word w. Suppose |w|=n, 1 <= L < n and
|F_L(w)|=n-L+1. For every other finite binary word v, some complete
DFA with L+2 states separates w and v. The accepting set, transitions,
and the choice of which word to accept can depend on v.

**Proof.** The length-L factors of w in left-to-right order are distinct
vertices. Each of its length-(L+1) factors defines a directed edge from
its length-L prefix to its length-L suffix. Together the edges form a
directed simple path of positive length. If F_{L+1}(v)=F_{L+1}(w),
then |v|>=L+1 and v spells a walk that uses every edge of the path and
no outside edge. That walk must start at the first vertex to use the
first edge. Thereafter there is a unique next edge until the final
vertex is reached. No edge exits that vertex. The walk spells exactly w,
contrary to v being different. Thus the symmetric difference of the
factor sets contains a pattern P. The standard occurrence DFA for P has
|P|+1 states. Before finding P it tracks the length of the longest
suffix that is a prefix of P; once it finds P it enters an absorbing
accepting state. Every transition is defined, including both loops at
the absorbing state. Since |P|=L+1 this proves the claim.

**PROVED.** For uniform U in {0,1}^n, with probability at least
1-binomial(n-L+1,2) 2^(-L), every finite v distinct from U has a
complete separator of size at most L+2. Take L=ceil((2+c)log_2 n)
for fixed c>0 and sufficiently large n to bound failure by n^(-c)/2.

**Proof.** Fix starting positions i<j for two L-windows. Expose bits
in order. At each of j through j+L-1, equality prescribes a single
value already seen j-i positions earlier. Each of the L constraints
has conditional probability 1/2 given past bits, even when the
two windows overlap. Union bound over the pairs and apply the first
result, before choosing any competitor v.

**PROVED.** The same bound holds with rho^L in place of 2^(-L) if each
next bit has conditional probability at most rho<1 of taking either
value, under every positive-probability history. The same sequential
conditioning works. In particular a fixed string under independent
bit flips with noise probability eta in (0,1/2] has rho=1-eta, uniformly
over the original template. With fixed eta and polynomially small failure
probability this gives O(log n) states.

## Simultaneous robustness to adversarial bit changes

**PROVED.** Fix 0<delta<1/4 and c>0. Put
L=ceil((2+c)log_2(n)/(1-h_2(2 delta))), where h_2 is binary entropy.
For all sufficiently large n, with probability at least 1-n^(-c)/2 over
uniform U, the following holds simultaneously for all binary W of
length n. If W differs from U in at most floor(delta L) positions of
every length-L interval, then for every finite v!=W there is a complete
DFA with at most L+2 states separating them. Changes may depend
arbitrarily on the entire realized U.

**Proof.** For two fixed starts i<j, each of the L pairwise bit differences
is an independent unbiased bit. More explicitly, condition on all bits
before j; at each subsequent position j+t the prescribed comparison XOR
with the already exposed bit at i+t determines exactly one value for the
fresh bit. Thus each length-L XOR string has probability 2^(-L).
The probability two such windows have Hamming distance <=2 floor(delta L)
is at most 2^(-L(1-h_2(2 delta))), by the standard binomial-tail
bound. Union bound over fewer than n^2/2 pairs. On the complementary
event the window distances exceed 2 floor(delta L). The triangle
inequality now gives strictly positive Hamming distance for each pair
of W-windows, even if their index intervals overlap. Apply the directed
path result.

For example, with probability tending to one the bound holds against
all o(log n) globally adversarial bit edits at once, or even linearly
many edits spread to respect the local constraint. A fixed global
budget h can be handled by taking any L large enough that h<=delta L
and the displayed tail bound is small, giving O(h+log n) states whenever
L<n; the elementary n+2-state prefix separator handles larger L.

## Insertions, deletions and substitutions

**PROVED.** Let U be uniform of length n, let h be a nonnegative
integer and let L>2h be an integer. Put m=L-2h. Except on an event
of probability at most

    n^2 binomial(L+h,m)^2 2^(-m),

every W at Levenshtein distance at most h from U is separable from
every other finite word by a complete DFA with L+2 states. This
includes changes in the length of W in either direction.

**Proof.** An edit alignment gives an order-preserving partial matching
of equal bits between U and W. At most h positions of U and at most h
of W are unmatched. A substitution leaves one unmatched position on
each side. Within any W interval of length L, the matched positions of
U lie in a span of length at most L+h. Indeed, that span contains the
inherited bits from the interval plus at most h unmatched positions
of U.

Suppose two L-windows of W coincide. At least L-2h aligned offsets
in the two windows are matched on both sides. Choose m such offsets
and let a_1<...<a_m and b_1<...<b_m be the matched U indices in the
earlier and later windows. We have a_i<b_i for every i by strict order
preservation, including for overlapping windows. Each list lies in a
span of length at most L+h. Moreover U[a_i]=U[b_i] for all i.

For fixed lists with these properties, reveal bits of U in order.
Each b_i prescribes a fresh independent bit from the bit at the
earlier a_i. The targets b_i are distinct. The m simultaneous
equalities have probability exactly 2^(-m). There are at most n choices
for the beginning of the span of each list and at most
binomial(L+h,m) choices of indices per span (clipping at the right
end only reduces the count). The union bound proves the probability
claim simultaneously for all W. If |W|>L, apply the factor theorem.
Otherwise the complete singleton-word DFA uses |W|+2<=L+2 states.

For L>=100h, the binomial term is at most 2^(0.21L) before squaring:
apply the binary-entropy estimate to binomial(L+h,3h) and use
h_2(0.03)<0.20 and (L+h)/L<=1.01. Since m>=0.98L, the exceptional
probability is at most n^2 2^(-L/2). In particular choose
L=ceil(max(100h,(4+2c)log_2 n)) for c>0. This gives O(h+log n) states
with failure at most n^(-c).

The same proof permits linearly many spread-out edits. It only requires
an increasing equal-symbol matching such that every W-window of length
L has at most h unmatched bits and the span of its matched U positions
has length at most L+h. These local conditions imply the identical
probability and state bounds. The elementary union bound here need not
give the optimal local edit density.

## A complementary counting bound for equal lengths

Let H_n(w)=max_{|v|=n,v!=w} s(w,v). All logarithms in this paragraph
are natural. **PROVED.** If k=floor(log n / log log n), then
Pr[H_n(U)<=k] <= 2^(-n+o(n)).

**Proof.** Let A_j count accessible rooted complete binary transition
graphs of size j up to rooted letter-preserving isomorphism, without
acceptance labels. An automorphism fixes every state reached from the
root by any word, hence is trivial. Restricting to labelings with
root 1, each orbit has (j-1)! members. Thus A_j <= j^(2j)/(j-1)!.
Associate to each word its ordered tuple of endpoints on one copy of
each graph of size at most k. Two words having the same tuple cannot
be separated by any complete DFA of size at most k, since in any
particular DFA only its accessible part can affect acceptance.
There are at most D=product_{j<=k} j^(A_j) possible tuples. At most
D length-n words can be singleton classes. Stirling's estimate gives
log log D <= k log k + O(k). Writing t=log n and h=log t, taking
k=floor(t/h) yields k log k <= t-(t/h)log h. Thus log D=o(n),
and division by 2^n gives the displayed probability bound. In fact
outside a set of probability at most D 2^(-epsilon n), a word has at
least 2^((1-epsilon)n) words in its tuple class, for any fixed epsilon>0.

## Sharp order with unrestricted competitor length

Define H_*(w)=sup_{v!=w} s(w,v), allowing every finite length.
**PROVED.** For any 0<epsilon<1 and fixed c>0, with probability tending
to one, H_*(U) is at least (1-epsilon)log_2 n - O(1) and at most
(2+c)log_2 n+3.

**Proof.** Set k=floor((1-epsilon)log_2 n). Among floor(n/k)
independent disjoint blocks of k bits, the probability none equals
0^k is at most exp(-floor(n/k)2^(-k))=o(1). For any w containing
0^k, replace that copy by 0^{k+lcm(1,...,k)} to obtain v. For any
transformation on at most k states, every starting point is on its
cycle after k steps, and each cycle length divides lcm(1,...,k).
Thus the replacement fixes the evaluation on every such graph,
regardless of context. The preceding uniform upper bound finishes.
This lower bound uses a strictly longer competitor.

In fact, any fixed polynomial allowance in competitor length suffices for
the logarithmic order. For fixed alpha>0 and
0<beta<min(alpha,1/ln 2), set k=floor(beta ln n). The same zero-run event
has probability tending to one. The prime number theorem in the form
log lcm(1,...,k)=(1+o(1))k bounds the length increase by n^alpha for
all sufficiently large n. Thus the maximum against competitors of length
at most n+n^alpha has order log n with high probability.

## Evidence and provenance

- Gabriel Bathie, [Separating words with automata in the half-adversarial case](https://arxiv.org/html/2608.28385v1), Theorem 1, gives O(log^(7/3) n polyloglog n) for a random word against every bounded-length adversary. The factor argument above improves this bound in the stated model and also allows arbitrarily long competitors.
- Bulatov, Karpova, Shur and Startsev, [Lower Bounds on Words Separation](https://arxiv.org/pdf/1609.03199), Fact 3(iii), give the exact DFA-side antecedent. Words with equal evaluations in the full transformation monoid on k states must have the same set of length-(k-1) factors. Combined with the reconstruction results in the next item, this directly implies the logarithmic half-adversarial bound. Both ingredients predate the present application.
- Ryan Gabrys and Olgica Milenkovic, [Unique Reconstruction of Coded Strings from Multiset Substring Spectra](https://arxiv.org/html/1804.04548), Proposition 1 and Lemma 2 give the substring-uniqueness criterion and a comparable counting bound, attributing the former to [Ukkonen (1992)](https://www.cs.helsinki.fi/u/ukkonen/TCS92.pdf). The criterion and logarithmic window regime are classical. Here the simple path argument is included for sets and arbitrary competitor length. The claimed comparison concerns the DFA bound.
- Arratia, Martin, Reinert and Waterman, [Poisson Process Approximation for Sequence Repeats](https://doi.org/10.1089/cmb.1996.3.425), study finer random-word reconstructibility probabilities. Łuczak and Szpankowski, [A Suboptimal Lossy Data Compression Based on Approximate Pattern Matching](https://doi.org/10.1109/18.623143), study approximate repetition lengths under mixing sources. Marcovich and Yaakobi, [Reconstruction of Strings from their Substrings Spectrum](https://arxiv.org/abs/1912.11108), Definition 1, use the same substring-distance condition as in the robustness corollary. Those sources concern reconstruction, approximate matching or compression. We use their established terminology and make no priority claim for the behavior of the repeat statistics.
- The edit argument uses counting of monotone off-diagonal self-matchings, familiar in work on [synchronization strings](https://arxiv.org/abs/1710.09795). Another related property concerns [edit distance between disjoint substrings](https://doi.org/10.1137/1.9781611975482.71). Our test allows overlapping source intervals and derives a statement about DFA separation simultaneously throughout a random center's Levenshtein ball.
- Demaine, Eisenstat, Shallit and Wilson, [Remarks on separating words](https://arxiv.org/abs/1103.4513), Proposition 3 concerns two random words and an O(1) expectation. Their unary-power indistinguishability argument underlies the different-length lower bound above.
- On November 23, 2026 searches for Bathie's title, logarithmic DFA separation of a random word from an adversarial word, Golan and Shallit with those terms, substring/reconstruction versions, and binary isoterms of full transformation semigroups located no primary paper stating this O(log n) half-adversarial DFA bound. Goralčík and Koubek's [1986 paper](https://doi.org/10.1007/3-540-16761-7_61) addresses the worst case. Jeffrey Shallit's [updated list of talks](https://cs.uwaterloo.ca/~shallit/talks.html) records the Chase bound and subsequent developments on other separation questions. The comparison is to Bathie's stated theorem. The searches do not establish unpublished status.
- **COMPUTATIONALLY VERIFIED.** Run `python experiments/sparse-spectrum.py --nmax 8`. Exhaustively checks all source lengths 2 through 8, all 1<=L<n with distinct L-factors, and all competitors of lengths 0 through 9, giving 1,612,716 source/competitor/L tests. It verifies nonempty symmetric differences, checks the union bound on each length, and exercises an independent occurrence DFA on a subset of the witnesses. A second mode `python experiments/sparse-spectrum.py --dfa-states 2 --nmax 12` enumerates the 13 rooted accessible transition graphs of size at most 2, finding ten endpoint classes at each length 4 through 12, with two singleton classes per length from 5 onwards.
- **COMPUTATIONALLY VERIFIED.** Run `python experiments/sparse-spectrum.py --robustness --nmax 10`. Over all binary words of lengths 2 through 10, the script verifies all 495 fixed-pair window-XOR histograms are exactly uniform. For all eligible sources and all bit flips with at most one change per window it checks the conclusions in 42,518 cases. The three console outputs are stored in `experiments/sparse-spectrum.out`, `experiments/sparse-signatures.out`, and `experiments/sparse-robustness.out`.
- **COMPUTATIONALLY VERIFIED.** Run `python experiments/sparse-spectrum.py --edits --nmax 8`. It verifies the exact match probability for 1,898 pairs of forward index lists over every source word of the indicated length. It checks all 11,996 instances in which a word in a radius-one Levenshtein ball has repeated windows of lengths 3 through the source length, and finds the required off-diagonal source matching in every instance. Output is in `experiments/sparse-edits.out`.

The edit-alignment test can be reproduced by running `python experiments/sparse-spectrum.py --edits --nmax 8`. It checks 1,898 order-preserving list-pair probabilities and 11,996 repeated-window edited words. [Output](../experiments/sparse-edits.out)

**UNKNOWN.** The lower and upper bounds for H_n differ by a factor of order
log log n. The unary-run lengthening argument cannot supply an equal-length
competitor. The deterministic reconstruction condition gives no general
bound better than the published worst-case result for S(n).
