import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

namespace SeparatingStrings

open Finset

/-- A convenient binary length bound for every number at most n+1. -/
def bitBudget (n : ℕ) : ℕ := Nat.log 2 (n + 1) + 1

theorem lt_two_pow_bitBudget (n : ℕ) : n + 1 < 2 ^ bitBudget n :=
  Nat.lt_pow_succ_log_self Nat.one_lt_two _

private theorem two_pow_le_centralBinom (h : ℕ) : 2 ^ h ≤ Nat.centralBinom h := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hg : 2 * Nat.centralBinom h ≤ Nat.centralBinom (h + 1) := by
      apply Nat.le_of_mul_le_mul_left (c := h + 1) _ (by omega)
      rw [Nat.succ_mul_centralBinom_succ]
      nlinarith [Nat.zero_le (h * Nat.centralBinom h)]
    rw [pow_succ']
    exact (Nat.mul_le_mul_left 2 ih).trans hg

/-- Every nonzero h-bit integer omits a divisor at most 2h. -/
theorem exists_small_nondivisor {z h : ℕ} (hz : 0 < z) (hsize : z < 2 ^ h) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 2*h ∧ ¬ d ∣ z := by
  by_contra! hall
  have hh : 0 < h := by
    by_contra! hn
    have : h = 0 := by omega
    simp [this] at hsize
    omega
  have hd : Nat.centralBinom h ∣ z := by
    apply (Nat.factorization_le_iff_dvd (Nat.centralBinom_ne_zero h) hz.ne').mp
    intro p
    by_cases hp : p.Prime
    · apply (hp.pow_dvd_iff_le_factorization hz.ne').mp
      exact hall _ (pow_pos hp.pos _) (Nat.pow_factorization_choose_le (by omega : 0 < 2*h))
    · simp [(Nat.centralBinom h).factorization_eq_zero_of_non_prime hp]
  exact (not_lt_of_ge ((two_pow_le_centralBinom h).trans (Nat.le_of_dvd hz hd))) hsize

private theorem small_distinguishing_modulus {x y h : ℕ} (hne : x ≠ y)
    (hx : x < 2^h) (hy : y < 2^h) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 2*h+2 ∧ x % d ≠ y % d := by
  let D : ℤ := (x : ℤ) - y
  have hD : D ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  have hDle : D.natAbs ≤ x+y := by simpa [D] using Int.natAbs_sub_le (x : ℤ) (y : ℤ)
  have hsize : D.natAbs < 2^(h+1) := by rw [pow_succ]; omega
  obtain ⟨d, hd, hdl, hnd⟩ := exists_small_nondivisor (Int.natAbs_pos.mpr hD) hsize
  refine ⟨d, hd, by omega, ?_⟩
  intro heq
  have he : (x : ZMod d) = (y : ZMod d) := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr heq
  apply hnd
  have hz : (D : ZMod d) = 0 := by simp [D, he]
  have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd D d).mp hz
  simpa using Int.natAbs_dvd_natAbs.mpr hh

theorem grouped_moment (S : Finset ℕ) (p m : ℕ) (hp : 0 < p) :
    (∑ a ∈ S, (a : ZMod p)^m) =
    ∑ i ∈ range p, ((S.filter (fun a => a%p=i)).card : ZMod p) * (i : ZMod p)^m := by
  have hmap : ∀ a ∈ S, a % p ∈ range p := fun a _ => mem_range.mpr (Nat.mod_lt _ hp)
  have h := Finset.sum_fiberwise_of_maps_to' hmap (fun i : ℕ => (i : ZMod p)^m)
  simpa [ZMod.natCast_mod, nsmul_eq_mul] using h.symm

theorem bounded_card {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 0 n) : S.card ≤ n+1 := by
  simpa using card_le_card hS

theorem bounded_moment {n m : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 0 n) :
    (∑ a ∈ S, a^m) < 2^((m+1)*bitBudget n) := by
  calc
    _ ≤ ∑ _a ∈ S, (n+1)^m := sum_le_sum fun a ha =>
      Nat.pow_le_pow_left ((mem_Icc.mp (hS ha)).2.trans (Nat.le_succ _)) _
    _ = S.card * (n+1)^m := by simp
    _ ≤ (n+1)^(m+1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ (bounded_card hS)
    _ < (2^bitBudget n)^(m+1) := Nat.pow_lt_pow_left (lt_two_pow_bitBudget n) (by omega)
    _ = _ := by rw [← pow_mul, Nat.mul_comm]

/-- A nonzero moment yields a residue and a bounded modular counter distinguishing
the two occurrence sets. Neither counting modulus is required to be prime. -/
theorem residue_count_separator {n N m : ℕ} {A B : Finset ℕ} (_hn : 3 ≤ n)
    (hA : A ⊆ Icc 0 n) (hB : B ⊆ Icc 0 n)
    (hm : (∑ a ∈ A, (a : ℤ)^m) - ∑ a ∈ B, (a : ℤ)^m ≠ 0) :
    ∃ p q i : ℕ, 2*N < p ∧ p ≤ 2*N + 2*(m+1)*bitBudget n + 2 ∧
      0 < q ∧ q ≤ 2*bitBudget n + 2 ∧ i < p ∧
      (A.filter (fun a => a%p=i)).card % q ≠ (B.filter (fun a => a%p=i)).card % q := by
  have hdiff : (∑ a ∈ A, a^m) ≠ ∑ a ∈ B, a^m := by
    intro he
    apply hm
    apply sub_eq_zero.mpr
    exact_mod_cast he
  obtain ⟨d, hd, hds, hres⟩ := small_distinguishing_modulus hdiff
    (bounded_moment hA) (bounded_moment hB)
  let p := d*(2*N/d+1)
  have hpl : 2*N < p := Nat.lt_mul_div_succ _ hd
  have hpu : p ≤ 2*N + 2*(m+1)*bitBudget n + 2 := by
    have hup : d * (2*N/d) ≤ 2*N := Nat.mul_div_le _ _
    dsimp [p]
    rw [Nat.mul_add, Nat.mul_one]
    rw [Nat.mul_assoc]
    omega
  have hp : 0 < p := by omega
  have hpres : (∑ a ∈ A, a^m) % p ≠ (∑ a ∈ B, a^m) % p := by
    intro he
    apply hres
    exact Nat.ModEq.of_dvd (dvd_mul_right d _) (show Nat.ModEq p _ _ from he)
  have hf : ∃ i < p, (A.filter (fun a => a%p=i)).card ≠ (B.filter (fun a => a%p=i)).card := by
    by_contra! hall
    apply hpres
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    push_cast
    rw [grouped_moment A p m hp, grouped_moment B p m hp]
    exact sum_congr rfl fun i hi => by rw [hall i (mem_range.mp hi)]
  obtain ⟨i, hi, hi'⟩ := hf
  have hca := (card_filter_le A (fun a => a%p=i)).trans (bounded_card hA)
  have hcb := (card_filter_le B (fun a => a%p=i)).trans (bounded_card hB)
  obtain ⟨q, hq, hqs, hmod⟩ := small_distinguishing_modulus hi'
    (hca.trans_lt (lt_two_pow_bitBudget n)) (hcb.trans_lt (lt_two_pow_bitBudget n))
  exact ⟨p, q, i, hpl, hpu, hq, hqs, hi, hmod⟩

end SeparatingStrings
