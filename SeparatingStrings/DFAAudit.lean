import SeparatingStrings.Counter
import SeparatingStrings.WorstCase
import Mathlib.Data.Fintype.EquivFin

namespace SeparatingStrings.DFAAudit

/-- The exact-length, distinct-pair domain is inhabited at every positive length. -/
theorem distinct_pair_at_length (n : ℕ) (hn : 0<n) :
    ∃ x y : List Bool, x.length=n ∧ y.length=n ∧ x ≠ y := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  refine ⟨false :: List.replicate k false, true :: List.replicate k false, ?_, ?_, ?_⟩ <;> simp

/-- Opposite acceptance forces two different terminal states. -/
theorem two_le_of_hasSeparator {x y : List Bool} {k : ℕ} (h : HasSeparator x y k) :
    2 ≤ k := by
  obtain ⟨σ,inst,M,hk,hx,hy⟩ := h
  rw [DFA.mem_accepts] at hx hy
  have hne : M.eval x ≠ M.eval y := fun he => hy (he ▸ hx)
  exact (Fintype.one_lt_card_iff.mpr ⟨_,_,hne⟩).trans_le hk

theorem two_le_S {n : ℕ} (hn : 0<n) : 2 ≤ S n := by
  obtain ⟨x,y,hx,hy,hne⟩ := distinct_pair_at_length n hn
  exact (two_le_of_hasSeparator (s_attained hne)).trans (s_le_S hx hy)

/-- Evaluate the actual extremum at the first positive length. -/
theorem S_one : S 1 = 2 := by
  apply le_antisymm _ (two_le_S (by decide))
  apply S_le_iff.mpr
  intro x y hx hy hne
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hx
  obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp hy
  have hab : b≠a := by
    rintro rfl
    exact hne rfl
  let M : DFA Bool Bool := ⟨(fun _ d => d), false, {a}⟩
  exact ⟨Bool,inferInstance,M,by decide,show a ∈ ({a} : Set Bool) by simp,
    show b ∉ ({a} : Set Bool) by simpa using hab⟩

/-- The residue-two length-two windows start just before the period-three
clock wraps. Both words contain a full match at the ignored start zero and
both end in a matching first bit at an incomplete eligible start five. -/
theorem wraparound_example :
    HasSeparator [true,false,true,false,false,true] [true,false,true,true,false,true] 12 := by
  let x := [true,false,true,false,false,true]
  let y := [true,false,true,true,false,true]
  let w (j : ℕ) : Bool := decide (j=0)
  have hmem (z : List Bool) (a : ℕ) : a ∈ occurrences z 2 w ↔
      a+2≤z.length ∧ z.getD a false=true ∧ z.getD (a+1) false=false := by
    rw [mem_occurrences]
    constructor
    · rintro ⟨h,hm⟩
      exact ⟨h,by simpa [w] using hm 0 (by decide),by simpa [w] using hm 1 (by decide)⟩
    · rintro ⟨h,h0,h1⟩
      refine ⟨h,fun j hj => ?_⟩
      have : j=0 ∨ j=1 := by omega
      rcases this with rfl|rfl <;> simpa [w]
  have hx : ((occurrences x 2 w).filter (fun a => a%3=2)) = {2} := by
    ext a
    simp only [Finset.mem_filter,hmem,Finset.mem_singleton]
    constructor
    · rintro ⟨⟨ha,_⟩,hr⟩
      change a+2≤6 at ha
      omega
    · rintro rfl
      decide
  have hy : ((occurrences y 2 w).filter (fun a => a%3=2)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨ha,hr⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb,_,hbit⟩ := (hmem y a).mp ha
    change a+2≤6 at hb
    have : a=2 := by omega
    subst a
    contradiction
  apply modular_occurrence_separator x y 2 3 2 2 w (by decide) (by decide) (by decide) (by decide)
  rw [hx,hy]
  decide

#print axioms SeparatingStrings.modular_occurrence_separator
#print axioms distinct_pair_at_length
#print axioms two_le_S
#print axioms S_one
#print axioms wraparound_example

end SeparatingStrings.DFAAudit
