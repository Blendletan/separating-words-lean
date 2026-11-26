import Mathlib.NumberTheory.Bertrand
import SeparatingStrings.Arithmetic

namespace SeparatingStrings

open Finset

/-- The small prime powers in the central binomial coefficient cost at most
one factor 2k per prime up to sqrt(2k); all larger primes occur at most once. -/
private theorem centralBinom_le_sqrt_mul_primorial (k : ℕ) (hk : 0 < k) :
    k.centralBinom ≤ (2*k)^Nat.sqrt (2*k) * primorial (2*k) := by
  let primes := (range (2*k+1)).filter Nat.Prime
  let val := fun p : ℕ => p ^ k.centralBinom.factorization p
  have hprod : (∏ p ∈ primes, val p) = k.centralBinom := by
    calc
      _ = ∏ p ∈ range (2*k+1), val p := by
        apply prod_filter_of_ne
        intro p _ hne
        contrapose! hne
        simp [val, Nat.factorization_eq_zero_of_non_prime _ hne]
      _ = _ := Nat.prod_pow_factorization_centralBinom k
  rw [← hprod, ← Finset.prod_filter_mul_prod_filter_not primes (· ≤ Nat.sqrt (2*k))]
  apply Nat.mul_le_mul
  · calc
      _ ≤ ∏ _p ∈ primes.filter (· ≤ Nat.sqrt (2*k)), (2*k) :=
        Finset.prod_le_prod' fun _ _ => Nat.pow_factorization_choose_le (by omega : 0 < 2*k)
      _ ≤ _ := by
        rw [prod_const]
        apply pow_right_mono₀ (by omega : 1 ≤ 2*k)
        calc
          _ ≤ (Icc 1 (Nat.sqrt (2*k))).card := by
            apply card_le_card
            intro p hp
            obtain ⟨hpp, hpr⟩ := mem_filter.mp hp
            exact mem_Icc.mpr ⟨(mem_filter.mp hpp).2.one_lt.le, hpr⟩
          _ = _ := by simp
  · calc
      _ ≤ ∏ p ∈ primes.filter (fun p => ¬p ≤ Nat.sqrt (2*k)), p := by
        apply Finset.prod_le_prod'
        intro p hp
        obtain ⟨hpp, hpr⟩ := mem_filter.mp hp
        have he : k.centralBinom.factorization p ≤ 1 :=
          Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp hpr))
        exact (pow_right_mono₀ (mem_filter.mp hpp).2.one_lt.le he).trans (pow_one p).le
      _ ≤ ∏ p ∈ primes, p := Finset.prod_le_prod_of_subset_of_one_le' (filter_subset _ _)
        (fun p hp _ => (mem_filter.mp hp).2.one_lt.le)
      _ = _ := rfl

/-- An explicit coarse Chebyshev lower bound for the primorial, deduced from
the central-binomial estimates in Mathlib's proof of Bertrand's postulate. -/
theorem primorial_double_gt_four_pow {k : ℕ} (hk : 512 ≤ k) :
    4^(2*k/3) < primorial (2*k) := by
  by_contra! h
  have hu := (centralBinom_le_sqrt_mul_primorial k (by omega)).trans
    (Nat.mul_le_mul_left _ h)
  have hpow := (Nat.mul_le_mul_left k hu).trans (by
    simpa only [Nat.mul_assoc] using bertrand_main_inequality hk)
  exact (not_lt_of_ge hpow) (Nat.four_pow_lt_mul_centralBinom k (by omega))

/-- A positive integer smaller than 2^h omits a prime above any requested
threshold c and at most 2*(512+2*c+h). -/
theorem exists_small_omitted_prime_above (c : ℕ) {z h : ℕ} (hz : 0 < z) (hs : z < 2^h) :
    ∃ p : ℕ, p.Prime ∧ c < p ∧ p ≤ 2*(512+2*c+h) ∧ ¬p ∣ z := by
  let k := 512 + 2*c + h
  have hk : 512 ≤ k := by dsimp [k]; omega
  have hprim : 2^k < primorial (2*k) := by
    calc
      _ ≤ 2^(2*(2*k/3)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 4^(2*k/3) := by rw [pow_mul]; norm_num
      _ < _ := primorial_double_gt_four_pow hk
  have htarget : primorial c * z < primorial (2*k) := by
    calc
      _ ≤ 4^c * z := Nat.mul_le_mul_right _ (primorial_le_4_pow c)
      _ < 4^c * 2^h := Nat.mul_lt_mul_of_pos_left hs (by positivity)
      _ = 2^(2*c+h) := by rw [pow_add, pow_mul]; norm_num
      _ ≤ 2^k := Nat.pow_le_pow_right (by decide) (by dsimp [k]; omega)
      _ < _ := hprim
  by_contra! hall
  have hh : primorial (2*k) ∣ primorial c * z := by
    apply Finset.prod_primes_dvd
    · intro p hp
      exact (mem_filter.mp hp).2.prime
    · intro p hp
      obtain ⟨hpr, hpp⟩ := mem_filter.mp hp
      by_cases hpc : p ≤ c
      · apply dvd_mul_of_dvd_left _ _
        exact dvd_prod_of_mem id (mem_filter.mpr ⟨mem_range.mpr (by omega), hpp⟩)
      · exact dvd_mul_of_dvd_right (hall p hpp (by omega) (Nat.le_of_lt_succ (mem_range.mp hpr))) _
  exact (not_lt_of_ge (Nat.le_of_dvd (Nat.mul_pos (primorial_pos c) hz) hh)) htarget

/-- Integer form. A single threshold theorem can be applied first to the
moment difference with threshold 2N, then to the class count with threshold zero. -/
theorem exists_small_omitted_int_prime_above (c : ℕ) {D : ℤ} {h : ℕ}
    (hD : D ≠ 0) (hs : D.natAbs < 2^h) :
    ∃ p : ℕ, p.Prime ∧ c < p ∧ p ≤ 2*(512+2*c+h) ∧ ¬(p : ℤ) ∣ D := by
  obtain ⟨p, hp, hpc, hpb, hnd⟩ := exists_small_omitted_prime_above c (Int.natAbs_pos.mpr hD) hs
  exact ⟨p, hp, hpc, hpb, fun hd => hnd (by simpa using Int.natAbs_dvd_natAbs.mpr hd)⟩

private theorem prime_distinguishing_modulus (c : ℕ) {x y h : ℕ} (hne : x ≠ y)
    (hx : x < 2^h) (hy : y < 2^h) :
    ∃ p : ℕ, p.Prime ∧ c < p ∧ p ≤ 2*(512+2*c+(h+1)) ∧ x % p ≠ y % p := by
  let D : ℤ := (x : ℤ) - y
  have hD : D ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  have hDle : D.natAbs ≤ x+y := by simpa [D] using Int.natAbs_sub_le (x : ℤ) (y : ℤ)
  have hsize : D.natAbs < 2^(h+1) := by rw [pow_succ]; omega
  obtain ⟨p, hp, hpc, hpb, hnd⟩ := exists_small_omitted_int_prime_above c hD hsize
  refine ⟨p, hp, hpc, hpb, ?_⟩
  intro heq
  have he : (x : ZMod p) = (y : ZMod p) := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr heq
  exact hnd ((ZMod.intCast_zmod_eq_zero_iff_dvd D p).mp (by simp [D, he]))

/-- Prime clock and counter witnesses for the occurrence-count reduction. Their
bounds are linear in the spacing threshold and the respective binary lengths. -/
theorem prime_residue_count_separator {n N m : ℕ} {A B : Finset ℕ}
    (hA : A ⊆ Icc 0 n) (hB : B ⊆ Icc 0 n)
    (hm : (∑ a ∈ A, (a : ℤ)^m) - ∑ a ∈ B, (a : ℤ)^m ≠ 0) :
    ∃ p q i : ℕ, p.Prime ∧ q.Prime ∧ 2*N < p ∧
      p ≤ 2*(513 + 4*N + (m+1)*bitBudget n) ∧ q ≤ 2*(513+bitBudget n) ∧ i < p ∧
      (A.filter (fun a => a%p=i)).card % q ≠ (B.filter (fun a => a%p=i)).card % q := by
  have hdiff : (∑ a ∈ A, a^m) ≠ ∑ a ∈ B, a^m := by
    intro he
    apply hm
    apply sub_eq_zero.mpr
    exact_mod_cast he
  obtain ⟨p, hp, hpl, hpb, hd⟩ := prime_distinguishing_modulus (2*N) hdiff
    (bounded_moment hA) (bounded_moment hB)
  have hf : ∃ i < p, (A.filter (fun a => a%p=i)).card ≠ (B.filter (fun a => a%p=i)).card := by
    by_contra! hall
    apply hd
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    push_cast
    rw [grouped_moment A p m hp.pos, grouped_moment B p m hp.pos]
    exact sum_congr rfl fun i hi => by rw [hall i (mem_range.mp hi)]
  obtain ⟨i, hi, hi'⟩ := hf
  have hca := (card_filter_le A (fun a => a%p=i)).trans (bounded_card hA)
  have hcb := (card_filter_le B (fun a => a%p=i)).trans (bounded_card hB)
  obtain ⟨q, hq, _, hqb, hmod⟩ := prime_distinguishing_modulus 0 hi'
    (hca.trans_lt (lt_two_pow_bitBudget n)) (hcb.trans_lt (lt_two_pow_bitBudget n))
  exact ⟨p, q, i, hp, hq, hpl, by omega, by omega, hi, hmod⟩

#print axioms prime_residue_count_separator

end SeparatingStrings
