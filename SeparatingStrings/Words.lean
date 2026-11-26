import SeparatingStrings.Statement
import Mathlib.Data.List.Basic

namespace SeparatingStrings

/-- Starting positions of complete occurrences of the first len bits of w. -/
noncomputable def occurrences (x : List Bool) (len : ℕ) (w : ℕ → Bool) : Finset ℕ := by
  classical
  exact (Finset.range (x.length+1)).filter
    (fun a => a + len ≤ x.length ∧ ∀ i < len, x.getD (a+i) false = w i)

@[simp] theorem mem_occurrences {x : List Bool} {len a : ℕ} {w : ℕ → Bool} :
    a ∈ occurrences x len w ↔
      a + len ≤ x.length ∧ ∀ i < len, x.getD (a+i) false = w i := by
  classical
  simp only [occurrences, Finset.mem_filter, Finset.mem_range]
  exact ⟨And.right, fun h => ⟨by omega, h⟩⟩

private def IsBlockPeriod (len : ℕ) (w : ℕ → Bool) (p : ℕ) : Prop :=
  ∀ i, i+p < len → w i = w (i+p)

private theorem occurrences_separated {N len : ℕ} {w : ℕ → Bool}
    (h : ∀ p, 0 < p → p < N → ¬IsBlockPeriod len w p) (x : List Bool) :
    Separated N (occurrences x len w) := by
  intro a ha b hb hab
  by_contra! hshort
  let p := b-a
  have hp : 0 < p := Nat.sub_pos_of_lt hab
  have hpN : p < N := by dsimp [p]; omega
  apply h p hp hpN
  intro i hi
  have h1 := (mem_occurrences.mp ha).2 (i+p) hi
  have h2 := (mem_occurrences.mp hb).2 i (by omega)
  have hpos : a + (i+p) = b+i := by dsimp [p]; omega
  rw [hpos] at h1
  exact h2.symm.trans h1

private theorem incompatible_short_periods {N L p q : ℕ} {f g : ℕ → Bool}
    (hL : L+1 = 2*N) (hpre : ∀ i < L, f i = g i) (hlast : f L ≠ g L)
    (hp : 0 < p) (hpN : p < N) (hq : 0 < q) (hqN : q < N)
    (hf : IsBlockPeriod (2*N) f p) (hg : IsBlockPeriod (2*N) g q) : False := by
  have e1 := hf (L-p) (by omega)
  have e2 := hg (L-p-q) (by omega)
  have e3 := hf (L-p-q) (by omega)
  have e4 := hg (L-q) (by omega)
  rw [show L-p+p = L by omega] at e1
  rw [show L-p-q+q = L-p by omega] at e2
  rw [show L-p-q+p = L-q by omega] at e3
  rw [show L-q+q = L by omega] at e4
  apply hlast
  exact e1.symm.trans ((hpre (L-p) (by omega)).trans (e2.symm.trans
    ((hpre (L-p-q) (by omega)).symm.trans (e3.trans ((hpre (L-q) (by omega)).trans e4)))))

/-- Distinct equal-length words disagree at an in-range bit. -/
theorem exists_mismatch {x y : List Bool} (hlen : x.length = y.length) (hne : x ≠ y) :
    ∃ j, j < x.length ∧ x.getD j false ≠ y.getD j false := by
  classical
  by_contra! h
  apply hne
  apply List.ext_getElem hlen
  intro i hx hy
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx,
    List.getElem?_eq_getElem hy] using h i hx

/-- The first mismatch is easy to read, or a length-2N block distinguishes
the words by N-separated occurrence sets. -/
theorem mismatch_or_separated_occurrences (x y : List Bool) (N : ℕ) (hN : 0 < N)
    (hlen : x.length = y.length) (hne : x ≠ y) :
    (∃ j, j < 2*N ∧ j < x.length ∧ x.getD j false ≠ y.getD j false) ∨
      ∃ w : ℕ → Bool, occurrences x (2*N) w ≠ occurrences y (2*N) w ∧
        Separated N (occurrences x (2*N) w) ∧ Separated N (occurrences y (2*N) w) := by
  classical
  have hmiss := exists_mismatch hlen hne
  let j := Nat.find hmiss
  obtain ⟨hj, hbits⟩ := Nat.find_spec hmiss
  change j < x.length at hj
  change x.getD j false ≠ y.getD j false at hbits
  by_cases hearly : j < 2*N
  · exact Or.inl ⟨j, hearly, hj, hbits⟩
  right
  let L := 2*N-1
  let a := j-L
  have hL : L+1 = 2*N := by dsimp [L]; omega
  have ha : a+L = j := by dsimp [a]; omega
  let f := fun i => x.getD (a+i) false
  let g := fun i => y.getD (a+i) false
  have hpre : ∀ i < L, f i = g i := by
    intro i hi
    by_contra h
    apply Nat.find_min hmiss (show a+i < j by omega)
    exact ⟨by omega, h⟩
  have hlast : f L ≠ g L := by simpa [f,g,ha] using hbits
  have hf : a ∈ occurrences x (2*N) f := mem_occurrences.mpr ⟨by omega, fun _ _ => rfl⟩
  have hg : a ∈ occurrences y (2*N) g := mem_occurrences.mpr ⟨by omega, fun _ _ => rfl⟩
  have hfg : a ∉ occurrences y (2*N) f := by
    intro h
    exact hlast ((mem_occurrences.mp h).2 L (by omega)).symm
  have hgf : a ∉ occurrences x (2*N) g := by
    intro h
    exact hlast ((mem_occurrences.mp h).2 L (by omega))
  by_cases hex : ∃ p, 0 < p ∧ p < N ∧ IsBlockPeriod (2*N) f p
  · obtain ⟨p,hp,hpN,hpf⟩ := hex
    have hnq : ∀ q, 0 < q → q < N → ¬IsBlockPeriod (2*N) g q :=
      fun _ hq hqN hqg => incompatible_short_periods hL hpre hlast hp hpN hq hqN hpf hqg
    exact ⟨g, fun h => hgf (h ▸ hg), occurrences_separated hnq x, occurrences_separated hnq y⟩
  · have hnp : ∀ p, 0 < p → p < N → ¬IsBlockPeriod (2*N) f p :=
      fun p hp hpN hpf => hex ⟨p,hp,hpN,hpf⟩
    exact ⟨f, fun h => hfg (h ▸ hf), occurrences_separated hnp x, occurrences_separated hnp y⟩

end SeparatingStrings
