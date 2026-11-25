import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NthRewrite
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SeparatingStrings

open Polynomial

private theorem chebyshev_natDegree_le (s : ℕ) : (Chebyshev.T ℝ (s : ℤ)).natDegree ≤ s := by
  induction s using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k hk hk' =>
    have hk1 : (Chebyshev.T ℝ ((k : ℤ) + 1)).natDegree ≤ k + 1 := by
      simpa using hk'
    change (Chebyshev.T ℝ ((k : ℤ) + 2)).natDegree ≤ k + 2
    rw [Chebyshev.T_add_two]
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · apply (natDegree_mul_le).trans
      have hX : ((2 : ℝ[X]) * X).natDegree ≤ 1 := by
        simpa using (natDegree_C_mul_le (2 : ℝ) X)
      omega
    · omega

/-- The normalized algebraic Fejér kernel on the real interval `[0,n]`. -/
theorem exists_fejer_kernel {n : ℝ} (hn : 0 < n) {s : ℕ} (hs : 0 < s) :
    ∃ P : ℝ[X], P.eval 0 = 1 ∧ P.natDegree ≤ s - 1 ∧
      ∀ t : ℝ, 0 < t → t ≤ n → |P.eval t| ≤ n / ((s : ℝ)^2 * t) := by
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  let T := Chebyshev.T ℝ (s : ℤ)
  have hdiv : (X - C 1 : ℝ[X]) ∣ T - 1 := by
    apply dvd_iff_isRoot.mpr
    simp [IsRoot, T]
  obtain ⟨q, hq⟩ := hdiv
  have hq_one : q.eval 1 = (s : ℝ)^2 := by
    have h := congrArg (fun f : ℝ[X] => f.derivative.eval 1) hq
    simpa [T, derivative_sub, derivative_mul, Chebyshev.T_derivative_eq_U, sq] using h.symm
  have hq_ne : q ≠ 0 := by
    intro heq
    rw [heq, eval_zero] at hq_one
    nlinarith [sq_pos_of_pos hs']
  have hdeg : q.natDegree ≤ s - 1 := by
    have h : (T - 1).natDegree ≤ s := by
      exact (natDegree_sub_le _ _).trans (max_le (chebyshev_natDegree_le s) (by simp))
    rw [hq, natDegree_mul (X_sub_C_ne_zero _) hq_ne, natDegree_X_sub_C] at h
    omega
  let a : ℝ[X] := 1 - C (2/n) * X
  have ha : a.natDegree ≤ 1 := by
    dsimp [a]
    exact (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  refine ⟨C (((s : ℝ)^2)⁻¹) * q.comp a, ?_, ?_, ?_⟩
  · simp [a, eval_comp, hq_one, ne_of_gt hs']
  · refine (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
    exact (Nat.mul_le_mul_left _ ha).trans (by simpa using hdeg)
  · intro t ht htn
    let y := 1 - (2/n)*t
    have hy₁ : -1 ≤ y := by
      dsimp [y]
      have h := (div_le_one hn).mpr htn
      linarith [show (2/n)*t = 2*(t/n) by ring]
    have hy₂ : y ≤ 1 := by
      dsimp [y]
      have : 0 ≤ 2/n*t := by positivity
      linarith
    have hcos : T.eval y = Real.cos ((s : ℝ) * Real.arccos y) := by
      dsimp [T]
      nth_rw 1 [← Real.cos_arccos hy₁ hy₂]
      simpa using Chebyshev.T_real_cos (Real.arccos y) (s : ℤ)
    have hrel := congrArg (fun f : ℝ[X] => f.eval y) hq
    simp only [eval_sub, eval_one, eval_mul, eval_X, eval_C] at hrel
    have hprod : (2/n*t) * q.eval y = 1 - T.eval y := by
      dsimp [y] at hrel ⊢
      linarith only [hrel, show ((1 - 2/n*t) - 1)*q.eval (1 - 2/n*t) =
        -(2/n*t*q.eval (1 - 2/n*t)) by ring]
    have hk_nonneg : 0 ≤ q.eval y := by
      by_contra! hh
      have h := mul_neg_of_pos_of_neg (show 0 < 2/n*t by positivity) hh
      rw [hprod, hcos] at h
      linarith [Real.cos_le_one ((s : ℝ)*Real.arccos y)]
    have hbound : (2/n*t) * q.eval y ≤ 2 := by
      rw [hprod, hcos]
      linarith [Real.neg_one_le_cos ((s : ℝ)*Real.arccos y)]
    have hscaled : t * q.eval y ≤ n := by
      have h := mul_le_mul_of_nonneg_left hbound hn.le
      have h' : n*((2/n*t)*q.eval y) = 2*(t*q.eval y) := by field_simp <;> ring
      linarith only [h, h']
    simp only [eval_mul, eval_C, eval_comp, a, eval_sub, eval_one, eval_X]
    change |((s : ℝ)^2)⁻¹ * q.eval y| ≤ _
    rw [abs_of_nonneg (mul_nonneg (by positivity) hk_nonneg), le_div_iff₀ (by positivity)]
    calc
      _ = t * q.eval y := by field_simp <;> ring
      _ ≤ n := hscaled

end SeparatingStrings
