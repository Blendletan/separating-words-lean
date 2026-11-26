import SeparatingStrings.Moments
import Mathlib.Tactic.NormNum

namespace SeparatingStrings.Audit

private def A : Finset ℕ := {0, 3, 8, 12}
private def B : Finset ℕ := {0, 4, 7, 12}

private def gap (S T : Finset ℕ) (m : ℕ) : ℤ :=
  (∑ a ∈ S, (a : ℤ)^m) - ∑ b ∈ T, (b : ℤ)^m

/-- The set constraints are inhabited for every pair of numerical parameters,
including both endpoints of the allowed range for N. -/
theorem domain_nonempty (n N : ℕ) :
    ∃ S T : Finset ℕ, S ⊆ Finset.Icc 0 n ∧ T ⊆ Finset.Icc 0 n ∧
      S ≠ T ∧ Separated N S ∧ Separated N T := by
  refine ⟨{0}, ∅, ?_, Finset.empty_subset _, by decide, ?_, ?_⟩
  · intro x hx
    have hx0 : x = 0 := Finset.mem_singleton.mp hx
    subst x
    simp
  · intro a ha b hb hab
    have ha0 : a = 0 := Finset.mem_singleton.mp ha
    have hb0 : b = 0 := Finset.mem_singleton.mp hb
    omega
  · intro a ha
    simp at ha

/-- Degree zero counts a point at the origin even when the second set is empty. -/
theorem zero_degree_witness :
    (0 : ℝ) ≤ 64 * (Real.log 3 + Real.sqrt ((3 : ℝ) * Real.log 3 / 3)) ∧
      gap {0} ∅ 0 = 1 := by
  constructor
  · have hlog := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)
    positivity
  · decide

/-- The common boundary positions cancel; the first two remaining positions
are adjacent, although both original sets are 3-separated. -/
theorem normalized_example : shiftSupport A B 3 = {0, 1, 4, 5} := by decide

theorem moment_values : gap A B 0 = 0 ∧ gap A B 1 = 0 ∧ gap A B 2 = 8 := by decide

/-- Instantiate the general theorem on a pair whose first distinguishing
degree is two, checking all its domain hypotheses. -/
theorem positive_degree_example :
    ∃ m : ℕ, 2 ≤ m ∧
      (m : ℝ) ≤ 64 * (Real.log 12 + Real.sqrt ((12 : ℝ) * Real.log 12 / 3)) ∧
      gap A B m ≠ 0 := by
  have hA : Separated 3 A := by
    intro a ha b hb hab
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at ha hb
    omega
  have hB : Separated 3 B := by
    intro a ha b hb hab
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at ha hb
    omega
  obtain ⟨m, hm, hgap⟩ := separated_moments 12 3 (by decide) (by decide) (by decide)
    A B (by decide) (by decide) (by decide) hA hB
  change gap A B m ≠ 0 at hgap
  refine ⟨m, ?_, hm, hgap⟩
  by_contra! hsmall
  have hcases : m = 0 ∨ m = 1 := by omega
  rcases hcases with rfl | rfl
  · exact hgap moment_values.1
  · exact hgap moment_values.2.1

/-- info: 'SeparatingStrings.separated_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SeparatingStrings.separated_moments
#print axioms positive_degree_example

end SeparatingStrings.Audit
