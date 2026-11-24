# The sharp tradeoff for covers of permutation orders

**PROVED.** Let $B(k,r)$ be the least possible maximum log integer in a list of at most $r$ positive integers such that each order of an element of the symmetric group on $k$ points divides some listed integer. All logs are natural. If $h=\log r\to\infty$ and $h^2\log k=o(k)$, then

$$
 B(k,r)=(1+o(1))\frac{k}{\log r}.
$$

The statement is along arbitrary sequences in the indicated range, including every polynomially growing list size. The proof uses the ordinary prime number theorem. The lower bound already holds when the orders to be covered are squarefree.

## Lower bound

Write $b=k/h$. Fix $0<c<1$ and suppose all list integers have log at most $cb$. Choose a fixed mesh $\delta>0$, a fixed integer cutoff $J\ge2$, and consider bins of primes

$$
 I_j=((j-1)\delta b,j\delta b],\quad j=2,\ldots,J.
$$

Set $t_j=j\delta, w_j=\delta e^{-t_j}, m_j=\lfloor h w_j\rfloor$. Independently and uniformly choose an $m_j$-element subset of primes from each bin and let $q$ be their combined product. Each bin has $N_j\sim\delta b/\log b$ primes by the prime number theorem at its fixed positive endpoints. In particular $N_j/h\to\infty$ by the growth hypothesis, so the sample exists. The sum of the selected primes is at most

$$
 b\sum_j t_j m_j\le k \sum_{j\ge1}\delta^2 j e^{-j\delta}
 =k\left(\frac{\delta}{2\sinh(\delta/2)}\right)^2\le k.
$$

For large $k$ all these prime cycle lengths fit in degree $k$. Their disjoint cycles, supplemented by fixed points, realize order $q$.

For a list integer $d$, write $f_j$ for the fraction of the primes in $I_j$ dividing $d$. The least log prime in each bin is $(1+o(1))\log b$, uniformly over these finitely many bins. Thus the weight of distinct primes dividing $d$ gives $\sum_j\delta f_j\le c+o(1)$, uniformly in $d$. Sampling without replacement yields $\Pr(q\mid d)\le\prod_j f_j^{m_j}$. Put $v_j=m_j/h, V=\sum_j v_j$. The weighted arithmetic-geometric mean inequality applied to $\delta f_j/v_j$ gives

$$
 h^{-1}\log\Pr(q\mid d)
 \le V\log\big((c+o(1))/V\big)+\sum_j v_j\log(v_j/\delta).
$$

Bins with zero selected count can be ignored, and positive counts with no divisor primes give probability zero. For fixed mesh and cutoff the right side converges to

$$
 W\log(c/W)-\sum_{j=2}^{J}t_j w_j,\qquad W=\sum_{j=2}^{J}w_j .
$$

Taking $J\to\infty$ first and then $\delta\downarrow0$, the two sums tend to 1. The limiting bound is $\log c-1<-1$. Choose the **finite** mesh and cutoff so that the bound is strictly below $-1$. Then for all sufficiently large $k$, $r\Pr(q\mid d)<1$, with a uniform exponential slack. A union bound shows that some order is missed. This proves the required liminf.

## Upper bound

Let $A(x)=\sum_{p^a\le x}\log(p^a)$, over prime powers with positive exponent. The primes contribute $x+o(x)$ by the prime number theorem and proper powers contribute $O(\sqrt{x}(\log x)^2)$ by counting possible bases and exponents. Thus $A(x)\sim x$ and $A(x)=O(x)$. In particular, as $u\to\infty$,

$$
 \sum_{p^a} \log(p^a)e^{-p^a/u}
 =u^{-1}\int_0^\infty A(t)e^{-t/u}\,dt=(1+o(1))u .
$$

For the last equivalence, substitute $t=us$ and apply dominated convergence with a constant times $s e^{-s}$.

Set $h'=h-6\log h>0$ for large $h$, $u=k/h'$, and $\Delta=b/h^2$. Divide $(0,k]$ into consecutive numerical intervals of width $\Delta$, except possibly a shorter final interval. In each, group its prime powers in increasing order, ending a piece when its accumulated logarithmic weight first reaches $\Delta$, or at the end of the interval. Empty pieces are omitted. There are at most $O(k/\Delta)=O(h^3)$ pieces since all except at most one per numerical interval have weight at least $\Delta$ and $A(k)=O(k)$. Each piece has weight at most $v=\Delta+\log k$. The growth assumption gives $hv/b\le 1/h+h^2\log k/k=o(1)$.

Select each piece $i$ independently with probability $p_i=e^{-z_i/u}$, where $z_i$ is its smallest prime power. Let $d$ be the product of every prime power in selected pieces. Its log $X$ is the sum of their weights. Since every $s$ in piece $i$ satisfies $z_i\ge s-\Delta$,

$$
 E X\le e^{\Delta/u}\sum_{p^a}\log(p^a)e^{-p^a/u}\le(1+o(1))b.
$$

For an actual permutation order $q$, let $S(q)$ contain its maximal powers of distinct primes. The sum of these powers is at most $k$. Indeed, assign each to a cycle divisible by it. Within each such cycle, their sum is at most their product and their product divides the cycle length (a singleton causes no loss). Let $J(q)$ be the set of pieces intersecting $S(q)$. Then $\sum_{i\in J(q)}z_i\le k$, so the probability of selecting them all is at least $e^{-h'}$. On this event $q\mid d$. The conditional mean of $X$ exceeds its unconditional mean by at most

$$
 \sum_{i\in J(q)}v(1-p_i)\le (v/u)\sum_{i\in J(q)} z_i\le vh'=o(b).
$$

The conditional variance sums only over free independent pieces, and is bounded by $v E X=o(b^2)$, uniformly over the feasible piece patterns. For fixed $\epsilon>0$, conditional Chebyshev therefore implies $X\le(1+\epsilon)b$ with probability at least $1/2$ for all sufficiently large $k$. For independent repeated trials, a given pattern fails to receive a divisible integer of acceptable size with probability at most

$$
 (1-e^{-h'}/2)^r\le \exp(-h^6/2).
$$

There are at most $2^{O(h^3)}$ patterns, hence with positive probability all are served. Retain only the acceptable integers. This proves the limsup, for every fixed $\epsilon$.

## Consequence and scope

Let $L_{\rm XR}(k)$ be the smallest length over **the particular** sequential positive-inverse recursion and binary substitution of Xu and Regan, with any order cover and enumeration. Then

$$
 \log L_{\rm XR}(k)=(1+o(1))k/\log k .
$$

Their equations (2) and (6) bound log length above by $\log 2+r\log 3+\max\log d$ and below by both $r\log 2$ and $\max\log d$. For the upper choose $r=\lfloor k/(\log k)^2\rfloor$. For the lower, if $r>k$, use the recursion's $r\log 2$ bound. Otherwise monotonicity gives $\max\log d\ge B(k,k)\sim k/\log k$. This settles the leading constant for that construction. It does not bound other positive identities from below and does not yield an improved unconditional bound on the automata function.

## What changes at the boundary

**PROVED.** For fixed $0<a\le\sqrt2$ and $h\sim a\sqrt{k/\log k}$, let $c_a$ be the unique solution of $c-a^2e^{-c}/4=1$. Then $\liminf B(k,r)/(k/h)\ge c_a>1$. Thus the leading coefficient in the main theorem changes at the boundary of its stated range.

Use the same bins, fixed mesh and prescribed counts as in the lower bound. Now $N_j/h\to 2\delta/a^2$ and $m_j/h\to\delta e^{-t_j}$, so each bin still has enough primes. Suppose a list row has $\log d\le cb$. Rows with vanishing probability of covering the sampled product can be discarded from the estimate. In each remaining row $f_jN_j\ge m_j$. All $m_j$ are positive for large $k$. For real $0\le x<f_j$, the second derivative of $\log((f_j-x)/(1-x))$ is $-(f_j-x)^{-2}+(1-x)^{-2}\le0$. Jensen's inequality for the exact without-replacement product therefore gives

$$
 \frac{\binom{f_j N_j}{m_j}}{\binom{N_j}{m_j}}\le g_j^{m_j},\qquad
 s_j=\frac{m_j-1}{2N_j},\qquad g_j=\frac{f_j-s_j}{1-s_j}.
$$

On the fixed grid, $s_j\to a^2e^{-t_j}/4$. Since $g_j=f_j-s_j(1-f_j)/(1-s_j)\le f_j-s_j(1-f_j)$, the effective budget $\sum_j\delta g_j$ is at most

$$
 c-\frac{a^2}{4}\sum_{j=2}^J\delta e^{-t_j}(1-f_j)+o(1)
$$

uniformly in the list row. To bound the last sum from below, use $0\le f_j\le1$ and $\sum_j\delta f_j\le c+o(1)$. The maximum of $\sum_j\delta e^{-t_j} f_j$ fills the earliest bins, at most one partially, by pairwise mass exchange. For the order of limits used in the main proof (first $k$, then $J$, then $\delta$), its limsup is at most $\int_0^c e^{-t}\,dt=1-e^{-c}$. The full weight sum tends to 1. Consequently the effective budget has limiting upper bound $c-a^2e^{-c}/4$. Substitute $g_j$ for $f_j$ in the weighted arithmetic-geometric mean argument. For every $c\in[1,c_a)$ that final budget is less than one, so a finite grid gives strictly less than $-1$ for the upper exponent of the one-row covering probability. This contradicts covering with $r$ rows. Taking $c$ up to $c_a$ proves the bound. Existence and uniqueness follow by strict increase for $c\ge1$.

## Run lengths in certificates using only the common-order relations

Take distinct equal-length positive binary macro words $U,V$. Suppose that for every permutation order $q$ in degree $k$, the two words evaluated on the distinguished generators of the free product $C_q*C_q$ agree. Replacing the two macro letters by $01,10$ then gives a permutation identity, since those permutations are conjugate. This hypothesis describes certificates that use only the two order relations on the macro letters. Xu and Regan's words satisfy this hypothesis by their positive-inverse proof.

**PROVED.** Remove the longest common prefix of $U,V$ and let $r$ be the number of distinct run lengths in the two remaining words. These lengths themselves form an order cover, so that $B(k,r)\le\log |U|$. Indeed, the two suffixes are nonempty and have different initial letters. The removed prefix cancels in every group. For $q\ge2$, if no run length is divisible by $q$, reducing each run modulo $q$ leaves a nonempty alternating reduced syllable sequence in the free product on each side. Their first syllables lie in different free factors, a contradiction by uniqueness of reduced normal form. Order $q=1$ divides every length. At most two previously absent run lengths can be introduced by trimming the prefix.

**PROVED, consequence at the Landau scale.** Write $H=\sqrt{k/\log k}$ and $M=\sqrt{k\log k}$. If $\log |U|\le(C+o(1))M$ for a fixed $C\ge1$, such a certificate needs at least $\exp((1/C-o(1))H)$ distinct run lengths. To justify using the converse at this boundary, fix $0<a<1/C$ and use budget $r'=\lfloor e^{aH}\rfloor$. The proof of the lower bound above only required $N_j\ge m_j$. At $h=\log r'\sim aH$, one has $\log b\sim(\log k)/2$, so $N_j/h\to 2\delta/a^2>w_j$ in every bin. All other steps of that proof apply verbatim. Thus $B(k,r')\ge (1-o(1))M/a$, which rules out $r\le r'$ for sufficiently large $k$. Let $a$ approach $1/C$. Adding or removing two distinct run lengths has no effect on the conclusion.

The sharpened critical-scale converse gives the stronger explicit coefficient $a=(1+1/(16C^2))/C$ in the lower bound on $\log r/H$. Indeed $a<\sqrt2$ and, with $c=Ca$, one has

$$
 c-1=\frac1{16C^2}<\frac{a^2e^{-c}}{4}
$$

since $a\ge1/C$, $c\le17/16$, and $e^{17/16}<4$. Thus $c<c_a$, and the same contradiction applies with the fixed budget $\lfloor e^{aH}\rfloor$.

This gives a constraint on the proposed Landau-scale construction in Xu and Regan §5.1. Any such construction using only the common-order relations requires exponentially many distinct run lengths on the indicated scale. A certificate exploiting additional relations of actual finite permutation groups falls outside this inference.

## Source and novelty comparison, 23 November 2026

The direct comparison is [Xu and Regan, arXiv:2610.11098v1](https://arxiv.org/html/2610.11098v1). Their Definition 3.2 defines the same covers, Lemma 5.1 obtains a constant-factor obstruction by selecting equally many primes from one interval, and Theorem A.1 obtains the leading coefficient 1 on the constructive side in the regime needed for permutation identities. Their proof of Theorem A.1 already uses exponential tilting and conditional concentration. Here that upper argument is adapted to arbitrary diverging log cover size below the specified scale. The converse uses many intervals with exponentially varying prescribed multiplicities, giving the matching coefficient. Searches for permutation order divisibility covers, symmetric group order spectrum covers, and positive identities surfaced the Xu–Regan paper and the earlier two-integer work of [Karpova and Shur](https://jalc.de/issues/2021/issue_26_1-2/abs-067.pdf). No equivalent sharp large-list converse was located in those searches. This is a comparison against located sources, not a priority claim.

Two further prior-art checks used weighted covering designs and knapsack subset covers, and the divisibility spectrum of a symmetric group. [Gordon, Kuperberg, Patashnik and Spencer](https://arxiv.org/abs/math/9511224) optimize covers of sets of fixed size by blocks of fixed size. [Singh and Kumar](https://arxiv.org/abs/2609.13016) study the number of element orders and give spectrum membership criteria. Their stated results do not give the two-budget asymptotic here.

## Reproducible finite checks

The script checks the run-length implication for 39,058 pairs equal in the free product for a given order. It also verifies the midpoint hypergeometric bound exactly for 7,770 triples of population, qualifying elements and sample size.

Run `python experiments/order_cover.py` and compare with `experiments/order_cover.out`. Exact search tests every degree from 4 through 16 and each list size from 1 through 4. Cycle partitions generate all orders, and explicit permutations give an independent check through degree 7. A separate experiment uses actual prime populations in the multibin converse and certifies the support budget by integer arithmetic. The floating-point evaluations of its predicted lower coefficient are 0.401004, 0.749398, and 0.894072 at log-list budgets 100, 1000, and 10000 respectively. These calculations illustrate the adversary and provide no asymptotic assumption.
