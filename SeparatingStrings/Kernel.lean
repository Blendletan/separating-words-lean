import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NthRewrite
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SeparatingStrings

open Polynomial

private theorem chebyshev_natDegree_eq (s : ℕ) : (Chebyshev.T ℝ (s : ℤ)).natDegree = s := by
  induction s using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k hk hk' =>
    have h₁ : (Chebyshev.T ℝ ((k : ℤ) + 1)).natDegree = k + 1 := by simpa using hk'
    have hne : Chebyshev.T ℝ ((k : ℤ) + 1) ≠ 0 := by
      intro h
      simp [h] at h₁
    have h₂ : ((2 : ℝ[X]) * X * Chebyshev.T ℝ ((k : ℤ) + 1)).natDegree = k + 2 := by
      rw [natDegree_mul (mul_ne_zero (by norm_num) X_ne_zero) hne,
        natDegree_mul (by norm_num) X_ne_zero, h₁]
      simp
      omega
    change (Chebyshev.T ℝ ((k : ℤ) + 2)).natDegree = k + 2
    rw [Chebyshev.T_add_two, natDegree_sub_eq_left_of_natDegree_lt (by omega), h₂]

/-- Remove the linear factor at 1 from the Chebyshev numerator. -/
noncomputable def fejerQuotient (s : ℕ) : ℝ[X] :=
  (Chebyshev.T ℝ (s : ℤ) - 1) /ₘ (X - C 1)

theorem fejerQuotient_spec (s : ℕ) :
    (X - C 1) * fejerQuotient s = Chebyshev.T ℝ (s : ℤ) - 1 := by
  apply mul_divByMonic_eq_iff_isRoot.mpr
  simp [IsRoot]

theorem fejerQuotient_eval_one (s : ℕ) : (fejerQuotient s).eval 1 = (s : ℝ)^2 := by
  have h := congrArg (fun f : ℝ[X] => f.derivative.eval 1) (fejerQuotient_spec s)
  simpa [derivative_sub, derivative_mul, Chebyshev.T_derivative_eq_U, sq] using h

/-- The normalized algebraic Fejér kernel on the position interval [0,n]. -/
noncomputable def fejerKernel (n : ℝ) (s : ℕ) : ℝ[X] :=
  C (((s : ℝ)^2)⁻¹) * (fejerQuotient s).comp (1 - C (2/n) * X)

@[simp] theorem fejerKernel_eval_zero (n : ℝ) {s : ℕ} (hs : 0 < s) :
    (fejerKernel n s).eval 0 = 1 := by
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  simp [fejerKernel, eval_comp, fejerQuotient_eval_one, hs'.ne']

theorem fejerKernel_natDegree {n : ℝ} (hn : 0 < n) {s : ℕ} (hs : 0 < s) :
    (fejerKernel n s).natDegree = s - 1 := by
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  have hlin : (C (2/n) * X : ℝ[X]).natDegree = 1 := by
    rw [natDegree_C_mul (by positivity : (2/n : ℝ) ≠ 0), natDegree_X]
  have ha : (1 - C (2/n) * X : ℝ[X]).natDegree = 1 := by
    apply (natDegree_sub_eq_right_of_natDegree_lt ?_).trans hlin
    simp [hlin]
  have hq : (fejerQuotient s).natDegree = s - 1 := by
    rw [fejerQuotient, natDegree_divByMonic _ (monic_X_sub_C _), natDegree_X_sub_C,
      natDegree_sub_eq_left_of_natDegree_lt (by simpa [chebyshev_natDegree_eq] using hs),
      chebyshev_natDegree_eq]
  rw [fejerKernel, natDegree_C_mul (by positivity : (((s : ℝ)^2)⁻¹) ≠ 0),
    natDegree_comp, ha, mul_one, hq]

/-- The quotient formula also holds outside the interval when its denominator is nonzero. -/
theorem fejerKernel_eval {n t : ℝ} (hn : n ≠ 0) (ht : t ≠ 0) (s : ℕ) :
    (fejerKernel n s).eval t =
      (1 - (Chebyshev.T ℝ (s : ℤ)).eval (1 - 2*t/n)) / ((s : ℝ)^2 * (2*t/n)) := by
  let u := 2*t/n
  have hu : u ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero ht) hn
  have h := congrArg (fun f : ℝ[X] => f.eval (1-u)) (fejerQuotient_spec s)
  simp only [eval_mul, eval_sub, eval_X, eval_C, eval_one] at h
  have hq : (fejerQuotient s).eval (1-u) = (1 - (Chebyshev.T ℝ (s : ℤ)).eval (1-u)) / u := by
    apply (eq_div_iff hu).mpr
    linear_combination -h
  simp only [fejerKernel, eval_mul, eval_C, eval_comp, eval_sub, eval_one, eval_X]
  rw [show 2/n*t = u by dsimp [u]; ring, hq]
  change _ = (1 - (Chebyshev.T ℝ (s : ℤ)).eval (1-u)) / ((s : ℝ)^2 * u)
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem fejer_numerator_bounds {n t : ℝ} (hn : 0 < n) (ht : 0 ≤ t) (htn : t ≤ n)
    (s : ℕ) :
    0 ≤ 1 - (Chebyshev.T ℝ (s : ℤ)).eval (1 - 2*t/n) ∧
    1 - (Chebyshev.T ℝ (s : ℤ)).eval (1 - 2*t/n) ≤ 2 := by
  let y := 1 - 2*t/n
  have hy₁ : -1 ≤ y := by
    dsimp [y]
    have h : 2*t/n ≤ 2 := (div_le_iff₀ hn).mpr (by linarith)
    linarith
  have hy₂ : y ≤ 1 := by
    dsimp [y]
    have : 0 ≤ 2*t/n := by positivity
    linarith
  have hcos : (Chebyshev.T ℝ (s : ℤ)).eval y = Real.cos ((s : ℝ) * Real.arccos y) := by
    nth_rw 1 [← Real.cos_arccos hy₁ hy₂]
    simp
  change 0 ≤ 1 - (Chebyshev.T ℝ (s : ℤ)).eval y ∧ 1 - (Chebyshev.T ℝ (s : ℤ)).eval y ≤ 2
  rw [hcos]
  exact ⟨sub_nonneg.mpr (Real.cos_le_one _), by linarith [Real.neg_one_le_cos ((s : ℝ)*Real.arccos y)]⟩

theorem fejerKernel_nonneg {n : ℝ} (hn : 0 < n) {s : ℕ} (hs : 0 < s) {t : ℝ}
    (ht : 0 ≤ t) (htn : t ≤ n) : 0 ≤ (fejerKernel n s).eval t := by
  rcases ht.eq_or_lt with h | h
  · rw [← h, fejerKernel_eval_zero _ hs]
    norm_num
  · rw [fejerKernel_eval hn.ne' h.ne']
    exact div_nonneg (fejer_numerator_bounds hn ht htn s).1 (by positivity)

theorem fejerKernel_abs_le {n : ℝ} (hn : 0 < n) {s : ℕ} (hs : 0 < s) {t : ℝ}
    (ht : 0 < t) (htn : t ≤ n) : |(fejerKernel n s).eval t| ≤ n / ((s : ℝ)^2 * t) := by
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  rw [abs_of_nonneg (fejerKernel_nonneg hn hs ht.le htn), fejerKernel_eval hn.ne' ht.ne']
  calc
    _ ≤ 2 / ((s : ℝ)^2 * (2*t/n)) :=
      div_le_div_of_nonneg_right (fejer_numerator_bounds hn ht.le htn s).2 (by positivity)
    _ = _ := by field_simp

/-- A polynomial normalized at zero with the Fejér decay estimate. -/
theorem exists_fejer_kernel {n : ℝ} (hn : 0 < n) {s : ℕ} (hs : 0 < s) :
    ∃ P : ℝ[X], P.eval 0 = 1 ∧ P.natDegree ≤ s - 1 ∧
      ∀ t : ℝ, 0 < t → t ≤ n → |P.eval t| ≤ n / ((s : ℝ)^2 * t) := by
  exact ⟨fejerKernel n s, fejerKernel_eval_zero _ hs, (fejerKernel_natDegree hn hs).le,
    fun _ ht htn => fejerKernel_abs_le hn hs ht htn⟩

end SeparatingStrings
