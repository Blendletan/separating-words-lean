import SeparatingStrings.Roots
import SeparatingStrings.Estimates
import SeparatingStrings.Nearby
import SeparatingStrings.Kernel

namespace SeparatingStrings
open Polynomial

/-- Endpoint certificate on any support with at most two indices in each spacing bin. -/
theorem sparse_certificate {n N : ℕ} (hn : 3 ≤ n) (hN : 0 < N) (S : Finset ℕ)
    (hs : ∀ t ∈ S, t ≤ n)
    (hbin : ∀ j, (S.filter (fun a => a / N = j)).card ≤ 2) :
    ∃ P : ℝ[X], P.eval 0 = 1 ∧
      (P.natDegree : ℝ) ≤ 64 * (Real.log n + Real.sqrt ((n:ℝ)*Real.log n/N)) ∧
      ∀ t ∈ S, t ≠ 0 → |P.eval (t:ℝ)| < 1/((n:ℝ)+1) := by
  classical
  let J := binCount n
  let T := J*N
  let E := S.filter (fun a => 0 < a ∧ a < T)
  have hJ : 0 < J := binCount_pos hn
  have hT : 0 < T := Nat.mul_pos hJ hN
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  have hpos : ∀ a ∈ E, 0 < a := fun _ ha => (Finset.mem_filter.mp ha).2.1
  have hnear : ∀ a ∈ E, a < J*N := fun _ ha => (Finset.mem_filter.mp ha).2.2
  have hbins (j : ℕ) (_ : j < J) : (E.filter (fun a => a/N=j)).card ≤ 2 := by
    refine (Finset.card_le_card ?_).trans (hbin j)
    intro a ha
    obtain ⟨haE, hj⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp haE).1, hj⟩
  have hcard := nearby_card E N J hN hnear hbins
  have hdeg := certificate_degree_bound hn hN
  let s := kernelOrder n T
  let Q := 6*J
  by_cases hTn : T ≤ n
  · obtain ⟨K,hK0,hKd,hK⟩ := exists_fejer_kernel (show (0:ℝ) < n by
        exact_mod_cast (show 0<n by omega)) (kernelOrder_pos (show 0<n by omega) hT)
    let P := rootProduct E * K^Q
    have hd : P.natDegree ≤ 2*J + Q*(s-1) := by
      exact (natDegree_mul_le).trans (Nat.add_le_add ((rootProduct_degree E).trans hcard)
        (natDegree_pow_le_of_le Q hKd))
    refine ⟨P, by simp [P, rootProduct_zero, hK0], (Nat.cast_le.mpr hd).trans hdeg, ?_⟩
    intro t ht ht0
    by_cases he : t < T
    · have hm : t ∈ E := Finset.mem_filter.mpr ⟨ht, Nat.pos_of_ne_zero ht0, he⟩
      simp only [P, eval_mul, rootProduct_root hm (Nat.pos_of_ne_zero ht0), zero_mul, abs_zero]
      positivity
    have ht' : (0:ℝ) < t := by exact_mod_cast Nat.pos_of_ne_zero ht0
    have htt : (T:ℝ) ≤ t := by exact_mod_cast Nat.le_of_not_gt he
    have hx : 1 ≤ (t:ℝ)/T := (one_le_div hT').2 htt
    have hscale := kernelOrder_scale (show 0 < n by omega) hT
    have hs0 : (0:ℝ) < s := by exact_mod_cast kernelOrder_pos (show 0<n by omega) hT
    have hk : |K.eval (t:ℝ)| ≤ 1/(4*((t:ℝ)/T)) := by
      refine (hK t ht' (by exact_mod_cast hs t ht)).trans ?_
      change (n:ℝ) / ((s:ℝ)^2 * t) ≤ _
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      field_simp
      change 4 * (n:ℝ) ≤ (s:ℝ)^2 * T at hscale
      nlinarith [mul_le_mul_of_nonneg_right hscale ht'.le]
    let W : ℝ := ∏ a ∈ E, (T:ℝ)/(a:ℝ)
    have hw : 0 ≤ W := Finset.prod_nonneg (fun a _ => by positivity)
    have hH := rootProduct_tail (E := E) hT' htt hpos (fun a ha => by
      exact_mod_cast (hnear a ha).le)
    have hb := (nearby_bounds E n N J hN hJ hTn hpos hnear hbins).2
    calc
      |P.eval (t:ℝ)| = |(rootProduct E).eval (t:ℝ)| * |K.eval (t:ℝ)|^Q := by
        simp [P, abs_mul, abs_pow]
      _ ≤ (((t:ℝ)/T)^E.card * W) * |K.eval (t:ℝ)|^Q := by gcongr
      _ ≤ W / 4^Q := damped_growth hx (abs_nonneg _) hw
        (show E.card ≤ Q by dsimp [Q]; omega) hk
      _ ≤ (n:ℝ)^2 * Real.exp (2*(J:ℝ)) / 4^Q :=
        div_le_div_of_nonneg_right hb (by positivity)
      _ < _ := tail_budget hn
  · refine ⟨rootProduct E, rootProduct_zero _, ?_, ?_⟩
    · have hd : (rootProduct E).natDegree ≤ 2*J + Q*(s-1) :=
        ((rootProduct_degree E).trans hcard).trans (Nat.le_add_right _ _)
      exact (Nat.cast_le.mpr hd).trans hdeg
    · intro t ht ht0
      have hm : t ∈ E := Finset.mem_filter.mpr ⟨ht, Nat.pos_of_ne_zero ht0,
        (hs t ht).trans_lt (Nat.lt_of_not_ge hTn)⟩
      rw [rootProduct_root hm (Nat.pos_of_ne_zero ht0), abs_zero]
      positivity

end SeparatingStrings
