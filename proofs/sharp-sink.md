# Universal sink entry for arbitrary transformations

## The theorem

Fix the alphabet size d. A sink means a terminal strongly connected component. On k points take d arbitrary transformations. Replace each by its Lth power and form the directed graph of these powered letters. Define F_d(k) as the least L|R| over positive integers L and nonempty words R such that R in the powered letters takes every point into a sink for every labeled tuple. Both L and R are chosen before the tuple. Logarithms are natural.

**PROVED.** As k tends to infinity,

    log F_2(k) = (√2 + o(1)) √(k log k).
    log F_d(k) = k log(d−1) + o(k)       for each fixed d ≥ 3.

The binary lower bound already holds with the first letter a permutation and the second idempotent. For d ≥ 3 the lower bound already holds with all letters idempotent. These are universal preprocessing costs. A separate minimum-rank argument is needed to transfer a permutation identity to the full transformation monoid.

## A common power and a sampling fact

For √k ≤ m < k put

    L = k ∏_{p prime ≤ m} p^floor(log k / log p).

It sends all points into the cyclic set of each letter on its first powered application. Each surviving cycle has size 1 or a prime >m. Indeed all prime factors of each original cycle length are removed to their full multiplicities, except possibly one prime >m, which has exponent one. If m is asymptotic to √(k log k/2), then log L = (1+o(1))m. The primes contribute θ(m)~m, and the extra powers contribute at most ∑_{a≥2} θ(k^(1/a)) = O(√k + k^(1/3) log k). Here θ is the sum of log primes up to its argument and terms with k^(1/a)<2 vanish. The initial factor k contributes log k.

Choose an exponent uniformly from 1 through k³. If the powered letter takes a given state into a cycle of size s on its first application, the probability to end in any specified u of its s positions is at least (1−k^(−2))u/s, since each residue appears at least floor(k³/s) times. The same estimate holds conditionally on the chosen cycle, for mixtures of starting states which lead to that cycle.

## Two arbitrary letters

Write A and B for the powered letters. Form a bipartite graph on their cycles, tagging each cycle by its letter. From an A-cycle U there is an arc to a B-cycle V if some x in U has Bx in V. Reverse the roles for arcs from B-cycles. If underlying sets intersect, both arcs are present. A terminal component of this graph gives a sink in the state graph by taking the union of its cycles. The union is closed, and one can travel between its points by following the component arcs and rotating around each intervening cycle. Every arc here is realized by a word on actual states.

Start a random window with a positive random power of A and alternate independent positive random powers of the two letters. This first selects an A-cycle and spreads the state through it with the lower bound above. Having selected cycle U, the chance of next selecting a prescribed successor V is at least (1−k^(−2)) t(U,V)/|U|, where t counts the points of U mapped into V by one application of the other letter. Conditional on selection of V, the independent exponent of that other letter again spreads the point in V. In particular t(U,V)≥max(1,|U∩V|) for an arc.

Choose a shortest directed path from the initial cycle to a terminal component. It is simple and has at most 2k vertices. The sets underlying any two nonconsecutive vertices are disjoint. For different letters an intersection would give a forward shortcut. For the same letter distinct cycles are disjoint.

Let N be the number of long cycles (size >m) on the path, including the final vertex when long, so N≤2k/m. Choose ε=1/log m. Mark an edge if both cycles are long and their intersection has size at least εm. Let E count those edges. Joined by the marked edges, the N long vertices form a forest with N−E components. Choose a representative in each component. The only possible overlaps among representatives are between consecutive vertices of the original path, with overlap less than εm. Their union has size at most k and at least (N−E)m − Nεm. Hence N−E ≤ (1+2ε)k/m.

Each long departure contributes log |U| to the negative log probability bound before accounting for t. Splitting log |U| as log m + log(|U|/m), the sum of the latter terms over all long vertices is at most 2k/m, since within each layer the cycles are disjoint. Each marked departure saves at least log(εm). Singletons cost zero before the near-uniform error. Thus the negative log probability of following the path is at most

    (N−E) log m + 2k/m + E log(1/ε) + O(1)
       ≤ (1+o(1))(k/m) log m.

The error from the approximate averaging is uniform over at most 2k steps. Once in the sink, later letters keep the state there. Windows of 2k+2 random powers therefore each have conditional hitting probability at least P=exp(−(1+o(1))(k/m) log m), uniformly in the initial state and the pair. With more than P^(-1) log(k^(2k+1)) independent windows, a union bound over all pairs and starts gives a realization successful for all of them. Each window has polynomial length in powered letters. Taking m asymptotic to √(k log k/2) gives the claimed binary upper bound after adding log L. The matching lower constant from the permutation/idempotent password construction is proved in [the binary transfer proof](rank-transfer.md).

## Three or more arbitrary letters

Take m=ceil(√k), for which log L=o(k). In the state graph allow as an edge any positive power of one powered letter. This enlarged graph has the same reachability and sinks. From an arbitrary point take a shortest path to a sink. Its length is at most k−1. Consecutive edges use different letters, since two powers of the same letter can be combined. No two edges use the same letter and arrive in the same cycle of that letter. If they did, the earlier edge could reach the later endpoint by adjusting its exponent, shortening the path.

In each window take k independently sampled exponents as above. Choose a uniform first letter and each subsequent letter uniformly among the d−1 alternatives to its predecessor. A nonempty prescribed path has letter probability at least d^(−1)(d−1)^(−(k−2)) for k≥2. Its target points, conditional on these letters, cost at most the sum of logs of the nontrivial cycle sizes appearing, plus O(1), in negative log probability. There are at most dk/m such cycles and none is reused, giving cost O(dk log k/m)=o(k). The zero-step case has already succeeded. The hitting probability per window is at least exp(−k log(d−1)−o(k)). As before, use independent windows and a union bound, this time over k^(dk+1) tuples and initial points. Polynomial factors contribute o(k) to the log cost.

For the lower bound fix a length-t password D over the d letters with no two consecutive letters equal, t=k−1. On states 0,...,t, with t absorbing, track the length j of the longest suffix of the input after collapsing runs that is a prefix of D, until occurrence of D. At j>0 a repeat of the jth letter of D is ignored. Otherwise update by taking the longest prefix of D that is a suffix of D[1..j] followed by the new letter. At j=0 the ordinary update works even if the letter repeats the last input, since j=0 certifies that the last input, if present, differs from the first letter of D. The usual longest-suffix induction proves that from state 0 it detects exactly occurrence in the collapsed word. Each letter acts idempotently. If its output j' is strictly between 0 and t, the last letter of the matched prefix is that input and a repeat is ignored. Output zero can occur only on a letter different from D's first, and t is absorbing.

From state j one can enter t by spelling the remaining suffix D[j+1..t] of the password. Thus the only sink is t. Powering leaves each of these automata unchanged. From state 0 a universal R must contain every such D in its collapsed word. There are d(d−1)^(t−1) choices, so |R|≥d(d−1)^(k−2)+k−2. This gives the lower exponential rate.

## Checks and provenance

**COMPUTATIONALLY VERIFIED.** [orbit-sinks.py](../experiments/orbit-sinks.py) enumerates all binary map pairs of degrees 2–4 for which each letter reaches its own cyclic set in one application. It independently computes sink states and checks orbit-component projection, shortest-path disjointness and edge-numerator bounds. It also checks idempotence, uniqueness of the sink and password recognition for all ternary reduced passwords of lengths 1–4 and all words of lengths 0–7. [Captured output](../experiments/orbit-sinks.out)

HHKK Proposition 4.5 uses common powers and common words to reach sinks and attain minimum rank when the first letter is a permutation. The binary overlapping-cycle bound extends the sharp sink estimate to arbitrary pairs. Work on universal synchronizing words already uses factor tests. The common exponent, the cost in original letters, and the terminal components of the powered tuple are material to the theorem here. Searches on powered transformations, universal sink and synchronization words, and idempotent alphabets located no prior theorem with these asymptotics. [HHKK](https://hexagonmath.org/pdf/2611.00314v1) · [Salomaa](https://www.jucs.org/jucs_8_2/generation_of_constants_and/Salomaa_A.pdf)

The same script checks all shortest paths to sinks using positive powers in every degree-3 three-letter tuple whose generators individually enter their cyclic sets in one step. Across 9,261 tuples, 32,211 shortest paths satisfied both the adjacent-letter and the distinct-tagged-cycle assertions used above.
