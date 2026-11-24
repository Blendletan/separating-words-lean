# Lean verification

The project pins Lean and Mathlib to v4.24.0. The target is `SeparatedMoments 64` in `SeparatingStrings/Statement.lean`. This definition records the proposition and supplies no proof of it.

The finite sets range over all natural positions in the closed interval from 0 to n. Spacing applies within each set separately. The two sets may overlap or be empty if they are distinct. Moments use integer powers, including 0^0 = 1; subtraction is integer subtraction. The degree bound uses natural logarithms and a real square root. The two constants in the informal big-O estimate are replaced by one absolute constant.

Outstanding obligations: normalization and extraction, bounds on nearby positions, kernel bounds, assembly of the certificate, explicit degree estimate, final axiom audit, and then the DFA and asymptotic reduction. A checked checkpoint requires a theorem with the target type. Run `lake build` from the repository root.
