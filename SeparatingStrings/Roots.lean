import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SeparatingStrings
open Polynomial

/-- A product with a prescribed root at every positive index in E. -/
noncomputable def rootProduct (E : Finset ℕ) : ℝ[X] :=
  ∏ a ∈ E, (1 - C (a:ℝ)⁻¹ * X)

theorem rootProduct_zero (E : Finset ℕ) : (rootProduct E).eval 0 = 1 := by
  simp [rootProduct, eval_prod]

theorem rootProduct_degree (E : Finset ℕ) : (rootProduct E).natDegree ≤ E.card := by
  refine (natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ _a ∈ E, 1 := by
      apply Finset.sum_le_sum
      intro a ha
      exact (natDegree_sub_le _ _).trans (max_le (by simp)
        ((natDegree_C_mul_le _ _).trans natDegree_X_le))
    _ = _ := by simp

theorem rootProduct_root {E : Finset ℕ} {a : ℕ} (ha : a ∈ E) (hp : 0 < a) :
    (rootProduct E).eval (a:ℝ) = 0 := by
  rw [rootProduct, eval_prod]
  apply Finset.prod_eq_zero ha
  simp [show (a:ℝ) ≠ 0 by positivity]

theorem rootProduct_tail {E : Finset ℕ} {T t : ℝ} (hT : 0 < T) (ht : T ≤ t)
    (hpos : ∀ a ∈ E, 0 < a) (hlt : ∀ a ∈ E, (a:ℝ) ≤ T) :
    |(rootProduct E).eval t| ≤ (t/T)^E.card * ∏ a ∈ E, (T/(a:ℝ)) := by
  rw [rootProduct, eval_prod, Finset.abs_prod]
  calc
    _ ≤ ∏ a ∈ E, ((t/T)*(T/(a:ℝ))) := by
      apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
      intro a ha
      have ha0 : (0:ℝ) < a := by exact_mod_cast hpos a ha
      have h1 : 1 ≤ t/(a:ℝ) := (one_le_div ha0).2 ((hlt _ ha).trans ht)
      simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
      rw [mul_comm (a:ℝ)⁻¹ t, ← div_eq_mul_inv, abs_of_nonpos (by linarith)]
      have heq : (t/T)*(T/(a:ℝ)) = t/a := by field_simp
      linarith
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const]

/-- Bound the product after spending one power of growth against each root. -/
theorem damped_growth {x k w : ℝ} {r Q : ℕ} (hx : 1 ≤ x) (hk : 0 ≤ k)
    (hw : 0 ≤ w) (hr : r ≤ Q) (h : k ≤ 1/(4*x)) :
    (x^r*w) * k^Q ≤ w / 4^Q := by
  have hx0 : 0 < x := by linarith
  have hkx : x*k ≤ (4:ℝ)⁻¹ := by
    have hh := (le_div_iff₀ (by positivity : 0 < 4*x)).mp h
    linarith
  calc
    _ ≤ (x^Q*w) * k^Q := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx hr) hw) (pow_nonneg hk Q)
    _ = w * (x*k)^Q := by rw [mul_pow]; ring
    _ ≤ w * ((4:ℝ)⁻¹)^Q := by gcongr
    _ = _ := by rw [inv_pow, div_eq_mul_inv]

end SeparatingStrings
