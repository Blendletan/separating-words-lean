# Separating binary words with small DFAs

This repository contains a Lean 4 proof that any two distinct binary words of equal length $n\ge 3$ can be separated by a complete deterministic finite automaton with at most $100000\,n^{1/3}(\log n)^2$ states. A DFA separates two words if it accepts exactly one of them. If $S(n)$ is the worst-case minimum number of states, the result gives $S(n)=O(n^{1/3}(\log n)^2)$.

The proof studies the starting positions of a block near the first differing letter. For distinct sets $A,B\subseteq\{0,\ldots,n\}$ with spacing at least $N$ within each set, a polynomial certificate gives an integer $m\ge0$ with

$$
m\le 64\left(\log n+\sqrt{n\log n/N}\right)
\qquad\text{and}\qquad
\sum_{a\in A}a^m\ne\sum_{b\in B}b^m.
$$

The certificate combines roots at nearby support positions with a normalized Fejér kernel. The DFA uses the distinguishing moment to choose a residue class of block starts and counts complete occurrences modulo a small integer. [Mathematical proof](proofs/separated-moments.md)

## Lean entry points

| Declaration | Result |
| --- | --- |
| [`SeparatingStrings.separated_moments`](SeparatingStrings/Moments.lean) | The moment bound with constant 64 for all $n\ge3$ and $1\le N\le n$. |
| [`SeparatingStrings.complete_dfa_bound`](SeparatingStrings/DFABound.lean) | A complete DFA of the stated size for each pair. |
| [`SeparatingStrings.worst_case_isBigO`](SeparatingStrings/DFABound.lean) | The asymptotic bound for the maximum of the exact minimum state counts. |

## Reproduce the verification

From the repository root, use Git and [Elan](https://github.com/leanprover/elan). The checked-in toolchain and manifest pin Lean and Mathlib to v4.24.0.

```sh
lake exe cache get
lake build
```

The default build checks the main results and the model audits. Their axiom reports use Lean's standard foundations `propext`, `Classical.choice`, and `Quot.sound`. The audit includes empty sets, cancellation at common endpoints, and occurrences that cross a DFA clock boundary. [Verification record](VERIFICATION.md) · [Build transcript](experiments/lean-verification.out)

## Research notes

The manuscript and related arguments are in [proofs/](proofs/). The [results index](RESULTS.md) records the status of each claim. [Sources](SOURCES.md) gives the literature context, and [experiments/](experiments/) contains scripts and their recorded output.
