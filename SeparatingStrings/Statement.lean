import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Order.Interval.Finset.Nat

namespace SeparatingStrings

/-- Distinct positions in the same set are at least N apart. -/
def Separated (N : ℕ) (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a < b → a + N ≤ b

/-- The exact target; the moment difference lives in ℤ, including at degree zero. -/
def SeparatedMoments (C : ℝ) : Prop :=
  ∀ (n N : ℕ), 3 ≤ n → 1 ≤ N → N ≤ n →
    ∀ (A B : Finset ℕ), A ⊆ Finset.Icc 0 n → B ⊆ Finset.Icc 0 n →
      A ≠ B → Separated N A → Separated N B →
        ∃ m : ℕ,
          (m : ℝ) ≤ C * (Real.log n + Real.sqrt ((n : ℝ) * Real.log n / N)) ∧
          ((∑ a ∈ A, (a : ℤ) ^ m) - ∑ b ∈ B, (b : ℤ) ^ m) ≠ 0

end SeparatingStrings
