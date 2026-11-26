# Lean verification of separated moments and the complete-DFA bound

The project pins Lean and Mathlib to v4.24.0. It verifies the distinguishing-moment lemma and its complete-DFA consequence in [separated-moments.md](proofs/separated-moments.md). The moment theorem has type `SeparatingStrings.SeparatedMoments 64`. The state bound is given both as a uniform inequality for every $n\ge3$ and as Mathlib big-O at infinity for the actual extremum $S(n)$. [Moment statement](SeparatingStrings/Statement.lean) · [DFA theorems](SeparatingStrings/DFABound.lean)

## Exact scope

For every natural $n\ge3$ and $1\le N\le n$, take two distinct finite sets $A,B$ of natural numbers contained in $\{0,\ldots,n\}$. A set is $N$-separated if $a+N\le b$ whenever $a<b$ are two of its elements. This is a condition on each set individually. Adjacent positions in opposite sets, common elements, an empty set on either side, and the endpoints 0 and $n$ are allowed.

The target asserts the existence of a natural $m$ with

$$
m\le64\left(\log n+\sqrt{n\log(n)/N}\right),\qquad
\sum_{a\in A}a^m-\sum_{b\in B}b^m\ne0.
$$

Positions are cast to integers before exponentiation and subtraction. The comparison with the degree bound casts $m$ to a real number and uses the real natural logarithm, division and square root. Degree zero counts elements, including $0^0=1$. The explicit constant 64 realizes the uniform big-O bound in the informal lemma. No effective algorithm or minimal degree is asserted.

## Proof correspondence

| Module | Claim and relation to the informal proof |
| --- | --- |
| [Translation.lean](SeparatingStrings/Translation.lean) | Removes common positions via the symmetric difference, then translates its least element $r$ to zero. Minimality ensures that natural subtraction $a-r$ agrees with the intended nonnegative difference. Each shifted side meets a bin in at most one position. The union has at most two. To recover a moment of the original sets, compose the certificate with $X-r$, expand in ordinary powers, and use the integer-to-real cast. The proof keeps either sign at $r$ and uses its absolute contribution of one. |
| [Nearby.lean](SeparatingStrings/Nearby.lean) | Counts the strictly positive positions $a<T=JN$ and bounds their number by $2J$. In the product bound, the first bin costs $n^2$. The positive bins give $(J^J/J!)^2\le \exp(2J)$ using the exponential series. This replaces the informal integral bound on the sum of log ratios by an equivalent factorial estimate. |
| [Kernel.lean](SeparatingStrings/Kernel.lean) | Realizes the normalized Fejér kernel as an actual polynomial by factoring $T_s(X)-1=(X-1)q(X)$. Evaluating the derivative at one gives $q(1)=s^2$. The affine substitution $X=1-2t/n$, Chebyshev's cosine identity and a degree estimate prove the required value and tail bound. |
| [Roots.lean](SeparatingStrings/Roots.lean) | The factor at a position $a$ is $1-a^{-1}X$. The finite product equals one at zero and vanishes at its positive roots. Its degree is at most the root count. The module proves its growth above $T$ and the effect of multiplying by the powered kernel. |
| [Estimates.lean](SeparatingStrings/Estimates.lean) | Uses $J=\lceil\log(n+1)\rceil$, $s=\lceil2\sqrt{n/T}\rceil$, $Q=6J$. It derives the coefficient 64 and bounds the value at each remaining position strictly below $1/(n+1)$. Using $n+1\le e^J\le4^J$ gives a convenient finite inequality in place of a decimal log estimate. |
| [Certificate.lean](SeparatingStrings/Certificate.lean) | Builds the product of near roots alone when $T>n$, and multiplies it by the $Q$th power of the kernel otherwise. Arbitrary signs off the origin are handled by the absolute tail bound. The proof of translation then bounds the number of other nonzero positions by $n$, so their combined absolute contribution is strictly below one. |
| [Moments.lean](SeparatingStrings/Moments.lean) | Chooses the minimum symmetric-difference element, checks the shifted support hypotheses, applies the certificate, and extracts the asserted integer moment. The stated restriction $N\le n$ is admissible even though this assembly does not need it. |

## Checks and status

The final check must compile the declaration itself with its stated type. The expected axiom list is `propext`, `Classical.choice`, and `Quot.sound`, Lean's standard foundations used by Mathlib. An occurrence of `sorryAx` or an additional project axiom in the transitive dependency report would invalidate this verification. A source search of the listed project modules found no declarations or uses of `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern`, or `native_decide`. The declaration audit also covers dependencies beyond those sources.

[Audit.lean](SeparatingStrings/Audit.lean) includes a nonvacuity witness for every admissible parameter pair and a degree-zero witness with an empty set. Its second example uses $A=\{0,3,8,12\}$, $B=\{0,4,7,12\}$, and $N=3$. It checks that the common endpoints cancel, the shifted support is $\{0,1,4,5\}$, and the first three signed moments are $0,0,8$. It also instantiates the general theorem with those sets. These examples check interpretation and boundary conventions.

Run `lake build` from the project root to check the default target, including the moment theorem and audit. To replay the main axiom output after building the dependencies, run `lake env lean SeparatingStrings/Moments.lean`. The audit also compares the main axiom report with its expected contents using `#guard_msgs`.

**Verified milestone.** The pinned Lean compiler accepted `separated_moments : SeparatedMoments 64` and `Audit.positive_degree_example`. The Lake transcript records successful builds for `Certificate`, `Moments` and `Audit`, and the standalone replay of the two `#print axioms` commands reports exactly `propext`, `Classical.choice`, and `Quot.sound`. A separate check of both nearby-position theorems reported the same dependency list.

## Complete-DFA reduction

The model takes binary words to be lists of Booleans. A witness to `HasSeparator x y k` contains a state type, its finite enumeration and a Mathlib DFA with at most $k$ states. Its transition function has type $\sigma\to\mathrm{Bool}\to\sigma$. Complementing the accepting set gives the other orientation with exactly the same states. [Separator.lean](SeparatingStrings/Separator.lean)

The word proof uses zero-based starts and tests every letter of a complete block. An overlapping pair of starts at distance below $N$ induces a short period. At the first mismatch the two possible blocks cannot both have such a period. The occurrence sets meet the hypotheses of the checked moment theorem, including the closed interval bound. [Words.lean](SeparatingStrings/Words.lean) · [WordReduction.lean](SeparatingStrings/WordReduction.lean)

The explicit state-count proof uses an elementary modification of the prime argument in the manuscript. If $0<z<2^h$, a central binomial coefficient supplies a positive integer $d\le2h$ that does not divide $z$. The least multiple of $d$ above $2N$ gives the clock modulus. Grouping power sums in $\mathbb Z/p\mathbb Z$ works for composite $p$ as well. A second small modulus distinguishes the ordinary counts. [Arithmetic.lean](SeparatingStrings/Arithmetic.lean)

The prime version is also included. Given a nonzero integer $D$ with $|D|<2^h$, the prime-witness theorem supplies a prime $p$ with $c<p\le 2(512+2c+h)$ that does not divide $D$. Its proof uses Mathlib's central-binomial estimates from Bertrand's postulate. Applying it at the two thresholds yields prime clock and counter witnesses with the growth rates in the manuscript. [PrimeModuli.lean](SeparatingStrings/PrimeModuli.lean)

The machine stores a clock in `Fin p`, a Boolean and a counter in `Fin q`. Induction on input prefixes proves that the clock counts from position zero, the Boolean records a matching proper prefix, and the counter records completed occurrences in the chosen residue class. The endpoint map $a\mapsto a+L-1$ proves equality with the number of qualifying starts, including windows crossing the clock boundary. [Counter.lean](SeparatingStrings/Counter.lean)

The parameter is exactly $N=\lceil n^{1/3}\log n\rceil$. The explicit estimates use it for $n\ge27$ and yield a state-count constant of 100000. Smaller admissible lengths can use a DFA reading a single differing position. [Numeric.lean](SeparatingStrings/Numeric.lean)

The formal extremum uses a natural infimum for each pair and a maximum over the finite space of pairs of length-$n$ words. The minimum is attained with exactly that many states for every distinct pair. For every positive $n$, a distinct pair attains the maximum. The zero assigned to diagonal pairs leaves this maximum unchanged. The empty distinct-pair domain at length zero has value zero by convention. The model audit proves $S(1)=2$ and tests a clock wrap, an ignored residue, and an incomplete final window. [Extrema](SeparatingStrings/WorstCase.lean) · [Model audit](SeparatingStrings/DFAAudit.lean)

The assembled proof gives

$$
S(n)\le 100000\,n^{1/3}(\log n)^2 \quad (n\ge3).
$$

An independent Lean invocation compiled DFABound.lean and printed the following transitive dependencies.

```text
'SeparatingStrings.complete_dfa_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'SeparatingStrings.worst_case_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'SeparatingStrings.worst_case_isBigO' depends on axioms: [propext, Classical.choice, Quot.sound]
```

To reproduce the checks from a checkout with Elan installed, run the commands below. The cache command obtains precompiled dependencies for the pinned Mathlib revision.

```sh
lake exe cache get
lake build
lake env lean SeparatingStrings/Moments.lean
lake env lean SeparatingStrings/DFABound.lean
```

**Final verification status, 2026-11-26.** The default Lake build succeeded with all 20 project modules reachable from its root. The pinned compiler was Lean 4.24.0, commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`. The main theorem and big-O axiom reports are also enforced with `#guard_msgs`. All requested proof obligations are discharged. [Axiom reports and build result](experiments/lean-verification.out)
