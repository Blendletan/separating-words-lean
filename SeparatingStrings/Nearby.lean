import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace SeparatingStrings

/-- Every occupied bin has index below the cutoff. -/
private theorem nearby_bin_lt {E : Finset ℕ} {N J a : ℕ} (hN : 0 < N)
    (hnear : ∀ a ∈ E, a < J * N) (ha : a ∈ E) : a / N < J :=
  (Nat.div_lt_iff_lt_mul hN).2 (hnear a ha)

/-- There are at most two nearby positions per bin. -/
theorem nearby_card (E : Finset ℕ) (N J : ℕ) (hN : 0 < N)
    (hnear : ∀ a ∈ E, a < J * N)
    (hbin : ∀ j < J, (E.filter (fun a => a / N = j)).card ≤ 2) :
    E.card ≤ 2 * J := by
  have hmap : ∀ a ∈ E, a / N ∈ Finset.range J := fun _ ha =>
    Finset.mem_range.mpr (nearby_bin_lt hN hnear ha)
  have hsum := Finset.sum_fiberwise_of_maps_to hmap (fun _ : ℕ => (1 : ℕ))
  calc
    E.card = ∑ j ∈ Finset.range J, (E.filter (fun a => a / N = j)).card := by
      simpa using hsum.symm
    _ ≤ ∑ _j ∈ Finset.range J, 2 := Finset.sum_le_sum fun j hj =>
      hbin j (Finset.mem_range.mp hj)
    _ = 2 * J := by simp [Nat.mul_comm]

/-- The product of the positive-bin bounds is a single term of the
exponential power series. -/
private theorem ratio_product (x : ℝ) (k : ℕ) :
    (∏ j ∈ Finset.range k, x / ((j : ℝ) + 1)) = x^k / k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

theorem nearby_bounds (E : Finset ℕ) (n N J : ℕ) (hN : 0 < N) (hJ : 0 < J)
    (hT : J * N ≤ n) (hpos : ∀ a ∈ E, 0 < a)
    (hnear : ∀ a ∈ E, a < J * N)
    (hbin : ∀ j < J, (E.filter (fun a => a / N = j)).card ≤ 2) :
    E.card ≤ 2 * J ∧
      (∏ a ∈ E, ((J * N : ℕ) : ℝ) / (a : ℝ)) ≤ (n : ℝ)^2 * Real.exp (2 * (J : ℝ)) := by
  refine ⟨nearby_card E N J hN hnear hbin, ?_⟩
  let weight : ℕ → ℝ
    | 0 => n
    | j+1 => (J : ℝ) / ((j : ℝ) + 1)
  let ratio := fun a : ℕ => ((J * N : ℕ) : ℝ) / (a : ℝ)
  have hmap : ∀ a ∈ E, a / N ∈ Finset.range (J+1) := by
    intro a ha
    exact Finset.mem_range.mpr (Nat.lt_succ_of_lt (nearby_bin_lt hN hnear ha))
  have hsize (j : ℕ) : (E.filter (fun a => a / N = j)).card ≤ 2 := by
    by_cases hj : j < J
    · exact hbin j hj
    · have he : E.filter (fun a => a / N = j) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro a ha
        obtain ⟨haE, eq⟩ := Finset.mem_filter.mp ha
        exact hj (eq ▸ nearby_bin_lt hN hnear haE)
      simp [he]
  have hone (j : ℕ) (hj : j ∈ Finset.range (J+1)) : 1 ≤ weight j := by
    cases j with
    | zero =>
      change (1 : ℝ) ≤ (n : ℝ)
      exact_mod_cast (show 1 ≤ n from le_trans (Nat.mul_pos hJ hN) hT)
    | succ j =>
      change 1 ≤ (J : ℝ) / ((j : ℝ) + 1)
      apply (one_le_div (by positivity : 0 < (j : ℝ)+1)).2
      have h := Finset.mem_range.mp hj
      exact_mod_cast (show j + 1 ≤ J by omega)
  have hle (j a : ℕ) (ha : a ∈ E) (hdiv : a / N = j) : ratio a ≤ weight j := by
    have ha' : (0 : ℝ) < a := by exact_mod_cast hpos a ha
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a from hpos a ha)
    cases j with
    | zero =>
      change ((J * N : ℕ) : ℝ) / (a : ℝ) ≤ (n : ℝ)
      apply (div_le_iff₀ ha').2
      exact (show ((J * N : ℕ) : ℝ) ≤ n by exact_mod_cast hT).trans
        (le_mul_of_one_le_right (by positivity) ha1)
    | succ j =>
      change ((J * N : ℕ) : ℝ) / (a : ℝ) ≤ (J : ℝ) / ((j : ℝ)+1)
      have hjN : (j+1)*N ≤ a := by
        rw [← hdiv]
        exact Nat.div_mul_le_self a N
      have hjN' : ((j : ℝ)+1)*(N : ℝ) ≤ (a : ℝ) := by exact_mod_cast hjN
      apply (div_le_div_iff₀ ha' (by positivity)).2
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hjN' (Nat.cast_nonneg J : (0 : ℝ) ≤ J)]
  have hpiece (j : ℕ) (hj : j ∈ Finset.range (J+1)) :
      (∏ a ∈ E.filter (fun a => a / N = j), ratio a) ≤ weight j ^ 2 := by
    calc
      _ ≤ ∏ _a ∈ E.filter (fun a => a / N = j), weight j := by
        apply Finset.prod_le_prod
        · intros
          dsimp [ratio]
          positivity
        · intro a ha
          obtain ⟨haE, eq⟩ := Finset.mem_filter.mp ha
          exact hle j a haE eq
      _ = weight j ^ (E.filter (fun a => a / N = j)).card := by simp
      _ ≤ weight j ^ 2 := pow_le_pow_right₀ (hone j hj) (hsize j)
  have hprod : (∏ j ∈ Finset.range (J+1), weight j ^ 2) =
      (n : ℝ)^2 * (((J : ℝ)^J / J.factorial)^2) := by
    rw [Finset.prod_range_succ']
    simp only [weight, sq, Finset.prod_mul_distrib, ratio_product]
    ring
  have hexp : (J : ℝ)^J / J.factorial ≤ Real.exp (J : ℝ) :=
    Real.pow_div_factorial_le_exp J (by positivity) J
  calc
    _ = ∏ j ∈ Finset.range (J+1), ∏ a ∈ E.filter (fun a => a / N = j), ratio a :=
      (Finset.prod_fiberwise_of_maps_to hmap ratio).symm
    _ ≤ ∏ j ∈ Finset.range (J+1), weight j ^ 2 := by
      apply Finset.prod_le_prod
      · intro j _
        apply Finset.prod_nonneg
        intro a _
        dsimp [ratio]
        positivity
      · exact hpiece
    _ = _ := hprod
    _ ≤ (n : ℝ)^2 * (Real.exp (J : ℝ))^2 := by gcongr
    _ = _ := by rw [two_mul, Real.exp_add, sq (Real.exp _)]

end SeparatingStrings
