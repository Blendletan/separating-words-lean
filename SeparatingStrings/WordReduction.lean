import SeparatingStrings.Words
import SeparatingStrings.Moments
import SeparatingStrings.Arithmetic

namespace SeparatingStrings

/-- Either an early position separates the words, or a single pattern and a single
residue class distinguish the words by their occurrence counts modulo q. -/
theorem separating_observation {n N : ℕ} (hn : 3 ≤ n) (hN : 1 ≤ N) (hNn : N ≤ n)
    {x y : List Bool} (hx : x.length = n) (hy : y.length = n) (hne : x ≠ y) :
    (∃ j, j < 2*N ∧ j < n ∧ x.getD j false ≠ y.getD j false) ∨
    ∃ (w : ℕ → Bool) (m p q i : ℕ),
      (m : ℝ) ≤ 64 * (Real.log n + Real.sqrt ((n : ℝ)*Real.log n/N)) ∧
      2*N < p ∧ p ≤ 2*N + 2*(m+1)*bitBudget n + 2 ∧
      0 < q ∧ q ≤ 2*bitBudget n + 2 ∧ i < p ∧
      ((occurrences x (2*N) w).filter (fun a => a%p=i)).card % q ≠
      ((occurrences y (2*N) w).filter (fun a => a%p=i)).card % q := by
  rcases mismatch_or_separated_occurrences x y N hN (hx.trans hy.symm) hne with h | h
  · exact Or.inl (by simpa only [hx] using h)
  obtain ⟨w,hdist,hA,hB⟩ := h
  have hsize (z : List Bool) (hz : z.length = n) :
      occurrences z (2*N) w ⊆ Finset.Icc 0 n := by
    intro a ha
    have ha' := (mem_occurrences.mp ha).1
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
  obtain ⟨m,hm,hD⟩ := separated_moments n N hn hN hNn _ _ (hsize x hx) (hsize y hy)
    hdist hA hB
  obtain ⟨p,q,i,hp,hp',hq,hq',hi,hcount⟩ :=
    residue_count_separator (N := N) hn (hsize x hx) (hsize y hy) hD
  exact Or.inr ⟨w,m,p,q,i,hm,hp,hp',hq,hq',hi,hcount⟩

end SeparatingStrings
