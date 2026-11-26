import SeparatingStrings.Estimates
import SeparatingStrings.Arithmetic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace SeparatingStrings

/-- The cube-root scale used for the clock modulus. -/
noncomputable def dfaScale (n : ℕ) : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)

/-- The window parameter in the separator construction. -/
noncomputable def dfaSpacing (n : ℕ) : ℕ := ⌈dfaScale n * Real.log n⌉₊

theorem dfaScale_cube (n : ℕ) : (dfaScale n)^3 = n := by
  simpa [dfaScale, one_div] using
    (Real.rpow_inv_natCast_pow (x := (n : ℝ)) (by positivity) (by decide : (3 : ℕ) ≠ 0))

private theorem log_one_le_of_three {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log n := by
  have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  exact (Real.le_log_iff_exp_le hn0).mpr (by linarith [Real.exp_one_lt_d9])

/-- A binary length estimate in terms of the natural logarithm. -/
theorem bitBudget_le_log {n : ℕ} (hn : 3 ≤ n) : (bitBudget n : ℝ) ≤ 4 * Real.log n := by
  let d := Nat.log 2 (n + 1)
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog := log_one_le_of_three hn
  have hpow : (2 : ℝ)^d ≤ (n : ℝ)+1 := by
    exact_mod_cast (Nat.pow_log_le_self 2 (by omega : n+1 ≠ 0))
  have hd : (d : ℝ) * Real.log 2 ≤ Real.log ((n : ℝ)+1) := by
    have h := Real.log_le_log (by positivity : 0 < (2 : ℝ)^d) hpow
    rwa [Real.log_pow] at h
  have hlog2 : Real.log ((n : ℝ)+1) ≤ 2 * Real.log n := by
    simpa [Real.log_pow] using
      (Real.log_le_log (by positivity : 0 < (n : ℝ)+1) (show (n : ℝ)+1 ≤ (n : ℝ)^2 by nlinarith))
  change ((d+1 : ℕ) : ℝ) ≤ _
  push_cast
  have h' := mul_le_mul_of_nonneg_left (show (2/3 : ℝ) ≤ Real.log 2 by
    linarith [Real.log_two_gt_d9]) (show 0 ≤ (d : ℝ) by positivity)
  linarith

private theorem scale_bounds {n : ℕ} (hn : 27 ≤ n) :
    3 ≤ dfaScale n ∧ Real.log n ≤ 3 * dfaScale n := by
  have hn27 : (27 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < dfaScale n := Real.rpow_pos_of_pos (by linarith) _
  have hF : 3 ≤ dfaScale n := by
    by_contra! hlt
    have h := pow_lt_pow_left₀ hlt hpos.le (by decide : (3 : ℕ) ≠ 0)
    rw [dfaScale_cube] at h
    linarith
  refine ⟨hF, ?_⟩
  calc
    Real.log (n : ℝ) = 3 * Real.log (dfaScale n) := by
      nth_rw 1 [← dfaScale_cube n]
      simp [Real.log_pow]
    _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos hpos]

theorem dfaSpacing_bounds {n : ℕ} (hn : 27 ≤ n) :
    1 ≤ dfaSpacing n ∧ dfaSpacing n ≤ n := by
  obtain ⟨hF, hL⟩ := scale_bounds hn
  have hL1 := log_one_le_of_three (by omega : 3 ≤ n)
  have hF0 : 0 < dfaScale n := by linarith
  unfold dfaSpacing
  constructor
  · exact Nat.ceil_pos.mpr (mul_pos hF0 (by linarith))
  · apply Nat.ceil_le.mpr
    have h₁ := mul_le_mul_of_nonneg_left hL hF0.le
    have h₂ := mul_le_mul_of_nonneg_right hF (sq_nonneg (dfaScale n))
    nlinarith only [h₁, h₂, dfaScale_cube n]

private theorem spacing_upper {n : ℕ} (hn : 27 ≤ n) :
    (dfaSpacing n : ℝ) ≤ 2 * dfaScale n * Real.log n := by
  have hF := (scale_bounds hn).1
  have hL := log_one_le_of_three (by omega : 3 ≤ n)
  have hF0 : 0 ≤ dfaScale n := by linarith
  have hFL := le_mul_of_one_le_right hF0 hL
  have h := Nat.ceil_lt_add_one (mul_nonneg hF0 (by linarith : 0 ≤ Real.log n))
  unfold dfaSpacing
  linarith

theorem dfa_direct_cost {n : ℕ} (hn : 27 ≤ n) :
    ((2 * dfaSpacing n + 3 : ℕ) : ℝ) ≤ 100000 * dfaScale n * (Real.log n)^2 := by
  have hF := (scale_bounds hn).1
  have hL := log_one_le_of_three (by omega : 3 ≤ n)
  have hF0 : 0 ≤ dfaScale n := by linarith
  have hFL := le_mul_of_one_le_right hF0 hL
  have hFL' := le_mul_of_one_le_right (mul_nonneg hF0 (by linarith : 0 ≤ Real.log n)) hL
  push_cast
  nlinarith only [hF, hFL, hFL', spacing_upper hn]

private theorem moment_le_scale {n m : ℕ} (hn : 27 ≤ n)
    (hm : (m : ℝ) ≤ 64 * (Real.log n + Real.sqrt ((n : ℝ)*Real.log n/dfaSpacing n))) :
    (m : ℝ) ≤ 256 * dfaScale n := by
  obtain ⟨hF, hL⟩ := scale_bounds hn
  have hN : (0 : ℝ) < dfaSpacing n := by
    exact_mod_cast (dfaSpacing_bounds hn).1
  have hs : Real.sqrt ((n : ℝ)*Real.log n/dfaSpacing n) ≤ dfaScale n := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by linarith, (div_le_iff₀ hN).mpr ?_⟩
    calc
      (n : ℝ) * Real.log n = (dfaScale n)^2 * (dfaScale n * Real.log n) := by
        nth_rw 1 [← dfaScale_cube n]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (sq_nonneg _)
  linarith

theorem dfa_modular_cost {n m p q : ℕ} (hn : 27 ≤ n)
    (hm : (m : ℝ) ≤ 64 * (Real.log n + Real.sqrt ((n : ℝ)*Real.log n/dfaSpacing n)))
    (hp : p ≤ 2*dfaSpacing n + 2*(m+1)*bitBudget n + 2)
    (hq : q ≤ 2*bitBudget n+2) :
    ((2*p*q : ℕ) : ℝ) ≤ 100000 * dfaScale n * (Real.log n)^2 := by
  have hF := (scale_bounds hn).1
  have hL := log_one_le_of_three (by omega : 3 ≤ n)
  have hF0 : 0 ≤ dfaScale n := by linarith
  have hL0 : 0 ≤ Real.log n := by linarith
  have hFL := le_mul_of_one_le_right hF0 hL
  have hb := bitBudget_le_log (by omega : 3 ≤ n)
  have hm1 : (m : ℝ) + 1 ≤ 257 * dfaScale n := by linarith [moment_le_scale hn hm]
  have hprod : ((m : ℝ) + 1) * bitBudget n ≤ (257 * dfaScale n) * (4 * Real.log n) :=
    mul_le_mul hm1 hb (by positivity) (by positivity)
  have hp' : (p : ℝ) ≤ 3000 * dfaScale n * Real.log n := by
    have h : (p : ℝ) ≤ 2 * (dfaSpacing n : ℝ) + 2*((m : ℝ)+1)*bitBudget n + 2 := by exact_mod_cast hp
    nlinarith only [h, hprod, spacing_upper hn, hFL, hF]
  have hq' : (q : ℝ) ≤ 10 * Real.log n := by
    have h : (q : ℝ) ≤ 2*(bitBudget n : ℝ)+2 := by exact_mod_cast hq
    linarith
  have hpr := mul_le_mul hp' hq' (by positivity) (by positivity)
  push_cast
  nlinarith only [hpr, mul_nonneg hF0 (sq_nonneg (Real.log n))]

end SeparatingStrings
