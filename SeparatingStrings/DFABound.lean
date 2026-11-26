import SeparatingStrings.WordReduction
import SeparatingStrings.Counter
import SeparatingStrings.Numeric
import SeparatingStrings.WorstCase
import Mathlib.Analysis.Asymptotics.Defs

namespace SeparatingStrings

/-- A uniform bound on the size of an actual complete binary DFA. -/
theorem complete_dfa_bound {n : ℕ} (hn : 3 ≤ n) {x y : List Bool}
    (hx : x.length = n) (hy : y.length = n) (hne : x ≠ y) :
    ∃ k : ℕ, HasSeparator x y k ∧
      (k : ℝ) ≤ 100000 * (n : ℝ)^(1/3 : ℝ) * (Real.log n)^2 := by
  by_cases hlarge : 27 ≤ n
  · let N := dfaSpacing n
    obtain ⟨hN,hNn⟩ := dfaSpacing_bounds hlarge
    rcases separating_observation (N := N) hn hN hNn hx hy hne with h | h
    · obtain ⟨j,hj,hjn,hbit⟩ := h
      refine ⟨j+3, position_separator (by omega) (by omega) hbit, ?_⟩
      have hc : j+3 ≤ 2*N+3 := by omega
      exact (Nat.cast_le.mpr hc).trans (dfa_direct_cost hlarge)
    · obtain ⟨w,m,p,q,i,hm,hp,hp',hq,hq',hi,hcounts⟩ := h
      exact ⟨2*p*q, modular_occurrence_separator x y (2*N) p i q w (by omega)
        hp hi hq hcounts, dfa_modular_cost hlarge hm hp' hq'⟩
  · obtain ⟨j,hj,hbit⟩ := exists_mismatch (hx.trans hy.symm) hne
    refine ⟨j+3, position_separator hj (by omega) hbit, ?_⟩
    have h3 : (3:ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0:ℝ) < n := by linarith
    have hlog : 1 ≤ Real.log n := (Real.le_log_iff_exp_le hn0).2 (by
      linarith [Real.exp_one_lt_d9])
    have hroot : (1:ℝ) ≤ (n:ℝ)^(1/3:ℝ) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    have hsq : 1 ≤ (Real.log n)^2 := by nlinarith [sq_nonneg (Real.log n - 1)]
    have hsmall : (↑(j+3) : ℝ) ≤ 30 := by exact_mod_cast (show j+3 ≤ 30 by omega)
    calc
      _ ≤ 30 := hsmall
      _ ≤ 100000 * (1:ℝ) * 1 := by norm_num
      _ ≤ _ := by gcongr

/-- The maximum of the minimum state counts satisfies the same uniform bound. -/
theorem worst_case_bound {n : ℕ} (hn : 3 ≤ n) :
    (S n : ℝ) ≤ 100000 * (n : ℝ)^(1/3 : ℝ) * (Real.log n)^2 :=
  S_le_real_of_forall (by positivity)
    (fun _x _y hx hy hne => complete_dfa_bound hn hx hy hne)

open Asymptotics Filter

/-- Big-O at infinity for the ordinary complete-DFA separating-words function. -/
theorem worst_case_isBigO :
    (fun n : ℕ => (S n : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^(1/3 : ℝ) * (Real.log n)^2) := by
  refine isBigO_iff.mpr ⟨100000, ?_⟩
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
  simp only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (S n : ℝ) by positivity),
    abs_of_nonneg (show 0 ≤ (n : ℝ)^(1/3 : ℝ) * (Real.log n)^2 by positivity)]
  simpa only [mul_assoc] using worst_case_bound hn

#print axioms complete_dfa_bound
#print axioms worst_case_bound
#print axioms worst_case_isBigO

end SeparatingStrings
