import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SeparatingStrings

noncomputable def binCount (n : ℕ) : ℕ := ⌈Real.log ((n : ℝ) + 1)⌉₊

noncomputable def kernelOrder (n T : ℕ) : ℕ := ⌈2 * Real.sqrt ((n : ℝ) / T)⌉₊

theorem binCount_pos {n : ℕ} (hn : 3 ≤ n) : 0 < binCount n := by
  apply Nat.ceil_pos.mpr
  apply Real.log_pos
  have : (3:ℝ) ≤ n := by exact_mod_cast hn
  linarith

theorem binCount_le {n : ℕ} (hn : 3 ≤ n) :
    (binCount n : ℝ) ≤ 4 * Real.log n := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have he : Real.exp 1 ≤ (n:ℝ) := by linarith [Real.exp_one_lt_d9]
  have hl : 1 ≤ Real.log n := (Real.le_log_iff_exp_le hn0).2 he
  have hlog : Real.log ((n:ℝ)+1) ≤ Real.log ((n:ℝ)*n) :=
    Real.log_le_log (by positivity) (by nlinarith)
  rw [Real.log_mul hn0.ne' hn0.ne'] at hlog
  have hceil := Nat.ceil_lt_add_one (Real.log_nonneg (show (1:ℝ) ≤ n+1 by linarith))
  unfold binCount
  linarith

theorem kernelOrder_pos {n T : ℕ} (hn : 0 < n) (hT : 0 < T) :
    0 < kernelOrder n T := by
  apply Nat.ceil_pos.mpr
  positivity

theorem kernelOrder_scale {n T : ℕ} (hn : 0 < n) (hT : 0 < T) :
    4 * (n:ℝ) ≤ (kernelOrder n T : ℝ)^2 * T := by
  have hT' : (0:ℝ) < T := by positivity
  have h := Nat.le_ceil (2 * Real.sqrt ((n:ℝ)/T))
  have hs : (2 * Real.sqrt ((n:ℝ)/T))^2 ≤ (kernelOrder n T : ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hs
  exact (div_le_iff₀ hT').mp (by convert hs using 1 <;> ring)

/-- Convert the integer construction degree to one uniform real bound. -/
theorem certificate_degree_bound {n N : ℕ} (hn : 3 ≤ n) (hN : 0 < N) :
    ((2 * binCount n + 6 * binCount n * (kernelOrder n (binCount n * N) - 1) : ℕ) : ℝ)
      ≤ 64 * (Real.log n + Real.sqrt ((n:ℝ) * Real.log n / N)) := by
  let J := binCount n
  have hJ : 0 < J := binCount_pos hn
  have hJ' : (0:ℝ) < J := by positivity
  have hN' : (0:ℝ) < N := by positivity
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hjlog : (J:ℝ) ≤ 4 * Real.log n := binCount_le hn
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  let x := Real.sqrt ((n:ℝ) / ((J:ℝ)*N))
  let y := Real.sqrt ((n:ℝ) * Real.log n / N)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hs := kernelOrder_pos (show 0 < n by omega) (Nat.mul_pos hJ hN)
  have hceil : ((kernelOrder n (J*N) - 1 : ℕ) : ℝ) ≤ 2*x := by
    rw [Nat.cast_sub (by omega : 1 ≤ kernelOrder n (J*N)), Nat.cast_one]
    have h := Nat.ceil_lt_add_one (show 0 ≤ 2*Real.sqrt ((n:ℝ)/(↑(J*N:ℕ):ℝ)) by positivity)
    simp only [kernelOrder, Nat.cast_mul] at h ⊢
    dsimp [x]
    linarith
  have hx2 : x^2 = (n:ℝ)/((J:ℝ)*N) := Real.sq_sqrt (by positivity)
  have hy2 : y^2 = (n:ℝ)*Real.log n/N := Real.sq_sqrt (by positivity)
  have hsq : ((J:ℝ)*x)^2 ≤ (2*y)^2 := by
    rw [mul_pow, hx2, mul_pow, hy2]
    field_simp [hJ'.ne', hN'.ne']
    nlinarith [mul_nonneg (sub_nonneg.mpr hjlog) hn'.le,
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hjlog) hn'.le) hJ'.le]
  have hxy : (J:ℝ)*x ≤ 2*y := le_of_sq_le_sq hsq (by positivity)
  change ((2 * J + 6 * J * (kernelOrder n (J*N) - 1) : ℕ) : ℝ) ≤ 64 * (Real.log n + y)
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hceil hJ'.le]

/-- The total of n positive tail terms remains strictly below the endpoint mass. -/
theorem tail_budget {n : ℕ} (hn : 3 ≤ n) :
    (n:ℝ)^2 * Real.exp (2 * (binCount n:ℝ)) / 4^(6*binCount n)
      < 1 / ((n:ℝ)+1) := by
  let J := binCount n
  have hJ : 0 < J := binCount_pos hn
  have hn0 : (0:ℝ) < (n:ℝ)+1 := by positivity
  have hex : Real.exp (J:ℝ) ≤ (4:ℝ)^J := by
    have h : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    simpa only [← Real.exp_nat_mul, mul_one] using pow_le_pow_left₀ (Real.exp_pos 1).le h J
  have hlog : (n:ℝ)+1 ≤ Real.exp (J:ℝ) := by
    rw [← Real.log_le_iff_le_exp hn0]
    exact Nat.le_ceil _
  let v := (4:ℝ)^J
  have hv : 1 < v := one_lt_pow₀ (by norm_num) hJ.ne'
  have hv0 : 0 ≤ v := hv.le.trans' zero_le_one
  have hn1 : (n:ℝ)+1 ≤ v := hlog.trans hex
  have hn2 : (n:ℝ)^2 ≤ v^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have he2 : Real.exp (2*(J:ℝ)) ≤ v^2 := by
    rw [two_mul, Real.exp_add, pow_two]
    exact mul_le_mul hex hex (Real.exp_pos _).le hv0
  have hprod : (n:ℝ)^2 * Real.exp (2*(J:ℝ)) * ((n:ℝ)+1) ≤ v^2*v^2*v := by gcongr
  have hlt : v^5 < v^6 := pow_lt_pow_right₀ hv (by omega)
  change (n:ℝ)^2 * Real.exp (2*(J:ℝ)) / 4^(6*J) < 1/((n:ℝ)+1)
  rw [div_lt_div_iff₀ (by positivity) hn0, one_mul, Nat.mul_comm 6 J, pow_mul]
  change _ < v^6
  exact lt_of_le_of_lt (by convert hprod using 1 <;> ring) hlt

end SeparatingStrings
