import SeparatingStrings.Statement

namespace SeparatingStrings

open Finset Polynomial

/-- Positions with nonzero coefficient in the difference of the two indicators. -/
def diffSupport (A B : Finset ℕ) : Finset ℕ := (A \ B) ∪ (B \ A)

/-- Shift the nonzero coefficients to place their first position at zero. -/
def shiftSupport (A B : Finset ℕ) (r : ℕ) : Finset ℕ :=
  (diffSupport A B).image (fun a => a - r)

theorem diffSupport_nonempty {A B : Finset ℕ} (h : A ≠ B) :
    (diffSupport A B).Nonempty := by
  classical
  by_contra he
  apply h
  ext x
  constructor
  · intro hx
    by_contra hb
    exact he ⟨x, mem_union_left _ (mem_sdiff.mpr ⟨hx, hb⟩)⟩
  · intro hx
    by_contra ha
    exact he ⟨x, mem_union_right _ (mem_sdiff.mpr ⟨hx, ha⟩)⟩

theorem zero_mem_shiftSupport {A B : Finset ℕ} {r : ℕ}
    (hr : r ∈ diffSupport A B) : 0 ∈ shiftSupport A B r := by
  exact Finset.mem_image.mpr ⟨r, hr, Nat.sub_self _⟩

theorem shiftSupport_le {A B : Finset ℕ} {r n t : ℕ}
    (hn : ∀ a ∈ diffSupport A B, a ≤ n) (ht : t ∈ shiftSupport A B r) : t ≤ n := by
  obtain ⟨a, ha, rfl⟩ := mem_image.mp ht
  exact (Nat.sub_le _ _).trans (hn a ha)

private theorem shifted_bin_card_le_one {A : Finset ℕ} {N r j : ℕ}
    (hN : 0 < N) (hA : Separated N A) (hr : ∀ a ∈ A, r ≤ a) :
    (((A.image fun a => a-r).filter fun t => t/N = j)).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨hi, hxi⟩ := mem_filter.mp hx
  obtain ⟨hj, hyj⟩ := mem_filter.mp hy
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hj
  have earlier {u v : ℕ} (hu : u ∈ A) (hv : v ∈ A) (huv : u < v) :
      (u-r)/N < (v-r)/N := by
    have hgap := hA u hu v hv huv
    have hbase := hr u hu
    have hshift : (u-r) + N ≤ v-r := by omega
    have hdiv : ((u-r)+N)/N ≤ (v-r)/N := Nat.div_le_div_right hshift
    rw [Nat.add_div_right _ hN] at hdiv
    omega
  rcases lt_trichotomy a b with hab | hab | hba
  · have hh := earlier ha hb hab
    omega
  · rw [hab]
  · have hh := earlier hb ha hba
    omega

theorem shiftSupport_bin_card {A B : Finset ℕ} {N r : ℕ}
    (hN : 0 < N) (hA : Separated N A) (hB : Separated N B)
    (hr : ∀ a ∈ diffSupport A B, r ≤ a) (j : ℕ) :
    ((shiftSupport A B r).filter (fun a => a/N = j)).card ≤ 2 := by
  classical
  have hleft : Separated N (A \ B) := fun a ha b hb =>
    hA a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1
  have hright : Separated N (B \ A) := fun a ha b hb =>
    hB a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1
  have hl := shifted_bin_card_le_one (r := r) (j := j) hN hleft
    (fun a ha => hr a (mem_union_left _ ha))
  have hh := shifted_bin_card_le_one (r := r) (j := j) hN hright
    (fun a ha => hr a (mem_union_right _ ha))
  rw [shiftSupport, diffSupport, Finset.image_union, Finset.filter_union]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add hl hh)

private theorem eval_sum_of_int_moments (A B : Finset ℕ) (q : ℝ[X])
    (h : ∀ i ≤ q.natDegree, (∑ x ∈ A, (x : ℤ)^i) = ∑ x ∈ B, (x : ℤ)^i) :
    (∑ x ∈ A, q.eval (x : ℝ)) = ∑ x ∈ B, q.eval (x : ℝ) := by
  classical
  simp_rw [Polynomial.eval_eq_sum_range]
  rw [Finset.sum_comm (s := A), Finset.sum_comm (s := B)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hi' : i ≤ q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hr : (∑ x ∈ A, (x : ℝ)^i) = ∑ x ∈ B, (x : ℝ)^i := by
    exact_mod_cast h i hi'
  rw [hr]

/-- A polynomial taking value one at a distinguished position makes the signed
sum strictly positive when oriented by the sign at that position. All other
weights may vary independently throughout [-1,1]. -/
theorem oriented_polynomial_sum_pos {S : Finset ℕ} {r n : ℕ}
    (hr : r ∈ S) (hcount : (S.erase r).card ≤ n) (p : ℝ[X]) (weight : ℕ → ℝ)
    (hroot : |weight r| = 1) (hp : p.eval (r : ℝ) = 1)
    (hw : ∀ a ∈ S.erase r, |weight a| ≤ 1)
    (htail : ∀ a ∈ S.erase r, |p.eval (a : ℝ)| ≤ 1 / ((n : ℝ)+1)) :
    0 < weight r * (∑ a ∈ S, weight a * p.eval (a : ℝ)) := by
  classical
  let g : ℕ → ℝ := fun a => weight a * p.eval (a : ℝ)
  have hgr : g r = weight r := by simp [g, hp]
  have hc : ((S.erase r).card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcount
  have htailSum : |∑ a ∈ S.erase r, g a| < 1 := calc
    |∑ a ∈ S.erase r, g a| ≤ ∑ a ∈ S.erase r, |g a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ S.erase r, (1 / ((n : ℝ)+1)) := by
      apply Finset.sum_le_sum
      intro a ha
      calc
        |g a| = |weight a| * |p.eval (a : ℝ)| := abs_mul _ _
        _ ≤ 1 * |p.eval (a : ℝ)| := mul_le_mul_of_nonneg_right (hw a ha) (abs_nonneg _)
        _ ≤ 1 / ((n : ℝ)+1) := by simpa using htail a ha
    _ = ((S.erase r).card : ℝ) / ((n : ℝ)+1) := by simp [div_eq_mul_inv]
    _ < 1 := by apply (div_lt_iff₀ (by positivity : 0 < (n : ℝ)+1)).mpr; linarith
  change 0 < weight r * (∑ a ∈ S, g a)
  rw [← Finset.sum_erase_add S g hr, hgr]
  obtain ⟨hl, hu⟩ := abs_lt.mp htailSum
  by_cases hs : 0 ≤ weight r
  · rw [abs_of_nonneg hs] at hroot
    rw [hroot, one_mul]
    linarith
  · rw [abs_of_neg (lt_of_not_ge hs)] at hroot
    have hneg : weight r = -1 := by linarith
    rw [hneg]
    linarith

/-- A polynomial localized at zero certifies a nonzero ordinary integer moment
of the original, unshifted sets. Common positions may lie outside the size cap. -/
theorem exists_ne_moment_of_certificate {A B : Finset ℕ} {r n : ℕ}
    (hr : r ∈ diffSupport A B) (hmin : ∀ a ∈ diffSupport A B, r ≤ a)
    (hn : ∀ a ∈ diffSupport A B, a ≤ n)
    (p : ℝ[X]) (hzero : p.eval 0 = 1)
    (htail : ∀ t ∈ shiftSupport A B r, t ≠ 0 → |p.eval (t : ℝ)| < 1 / ((n : ℝ)+1)) :
    ∃ j ≤ p.natDegree, (∑ a ∈ A, (a : ℤ)^j) ≠ ∑ b ∈ B, (b : ℤ)^j := by
  classical
  by_contra! hall
  let q : ℝ[X] := p.comp (X - C (r : ℝ))
  have hdeg : q.natDegree ≤ p.natDegree := by
    calc
      q.natDegree ≤ p.natDegree * (X - C (r : ℝ)).natDegree := Polynomial.natDegree_comp_le
      _ = p.natDegree := by rw [Polynomial.natDegree_X_sub_C (r : ℝ), Nat.mul_one]
  let f : ℕ → ℝ := fun a => q.eval (a : ℝ)
  have heq : (∑ a ∈ A, f a) = ∑ b ∈ B, f b :=
    eval_sum_of_int_moments A B q (fun j hj => hall j (hj.trans hdeg))
  have hf (a : ℕ) (ha : a ∈ diffSupport A B) : f a = p.eval ((a-r : ℕ) : ℝ) := by
    simp [f, q, Polynomial.eval_comp, Nat.cast_sub (hmin a ha)]
  have hzero' : f r = 1 := by
    rw [hf r hr]
    simpa using hzero
  let weight : ℕ → ℝ := fun a => if a ∈ A then 1 else -1
  let w : ℕ → ℝ := fun a => weight a * f a
  have hweight (a : ℕ) : |weight a| = 1 := by
    by_cases ha : a ∈ A <;> simp [weight, ha]
  have hdisj : Disjoint (A \ B) (B \ A) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    exact (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1
  have hplus : (∑ a ∈ A \ B, w a) = ∑ a ∈ A \ B, f a := by
    apply Finset.sum_congr rfl
    intro a ha
    simp [w, weight, (mem_sdiff.mp ha).1]
  have hminus : (∑ a ∈ B \ A, w a) = -(∑ a ∈ B \ A, f a) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    simp [w, weight, (mem_sdiff.mp ha).2]
  have htotal : (∑ a ∈ diffSupport A B, w a) = 0 := by
    rw [diffSupport, Finset.sum_union hdisj, hplus, hminus]
    have h₁ := Finset.sum_inter_add_sum_diff A B f
    have h₂ := Finset.sum_inter_add_sum_diff B A f
    rw [Finset.inter_comm B A] at h₂
    linarith
  let E := (diffSupport A B).erase r
  have hcount : E.card ≤ n := by
    have he : diffSupport A B ⊆ range (n+1) := by
      intro a ha
      exact mem_range.mpr (Nat.lt_succ_of_le (hn a ha))
    have hc := Finset.card_le_card he
    rw [Finset.card_range] at hc
    dsimp [E]
    rw [Finset.card_erase_of_mem hr]
    omega
  have hbounded (a : ℕ) (ha : a ∈ E) : |f a| ≤ 1 / ((n : ℝ)+1) := by
    have hmem := Finset.mem_erase.mp ha
    have hmin' := hmin a hmem.2
    have hne : a-r ≠ 0 := by have := hmem.1; omega
    rw [hf a hmem.2]
    exact (htail _ (Finset.mem_image.mpr ⟨a, hmem.2, rfl⟩) hne).le
  have hpositive := oriented_polynomial_sum_pos hr hcount q weight (hweight r) hzero'
    (fun a _ => (hweight a).le) hbounded
  change 0 < weight r * (∑ a ∈ diffSupport A B, w a) at hpositive
  simp [htotal] at hpositive

end SeparatingStrings
