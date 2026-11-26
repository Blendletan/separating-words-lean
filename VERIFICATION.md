# Lean verification of the separated-set moment bound

The project pins Lean and Mathlib to v4.24.0. The informal statement audited here is the distinguishing-moment lemma in [separated-moments.md](proofs/separated-moments.md). The formal target is `SeparatingStrings.separated_moments : SeparatedMoments 64`. Its hypotheses and conclusion are defined in [Statement.lean](SeparatingStrings/Statement.lean).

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

Run `lake build` from the project root to check the main theorem. Run `lake build +SeparatingStrings.Audit` to check the separate audit module, including the additional examples. To replay the axiom output after building the dependencies, run `lake env lean SeparatingStrings/Audit.lean`.

**Verified milestone.** The pinned Lean compiler accepted `separated_moments : SeparatedMoments 64` and `Audit.positive_degree_example`. The Lake transcript records successful builds for `Certificate`, `Moments` and `Audit`, and the standalone replay of the two `#print axioms` commands reports exactly `propext`, `Classical.choice`, and `Quot.sound`. A separate check of both nearby-position theorems reported the same dependency list.

This verifies the separated-set moment lemma. The complete DFA state bound still requires checked statements for the word-to-occurrence reduction, the existence and size of distinguishing moduli, the complete counter automaton and its state count, and the final asymptotic parameter choice. These assertions are outside the type `SeparatedMoments 64`.
