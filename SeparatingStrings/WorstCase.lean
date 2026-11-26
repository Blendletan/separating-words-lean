import SeparatingStrings.Separator
import SeparatingStrings.Words
import Mathlib.Data.Nat.Lattice
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.Floor.Ring

namespace SeparatingStrings

theorem HasSeparator.mono {x y : List Bool} {k K : ℕ} (h : HasSeparator x y k)
    (hk : k ≤ K) : HasSeparator x y K := by
  obtain ⟨σ, inst, M, hm, hx, hy⟩ := h
  exact ⟨σ, inst, M, hm.trans hk, hx, hy⟩

private def lengthDFA (bound target : ℕ) : DFA Bool (Fin (bound+1)) where
  start := 0
  step := fun s _ => ⟨min (s.val + 1) bound, by omega⟩
  accept := {s | s.val = target}

private theorem lengthDFA_run (bound target : ℕ) (w : List Bool) (s : Fin (bound+1)) :
    ((lengthDFA bound target).evalFrom s w).val = min (s.val + w.length) bound := by
  induction w generalizing s with
  | nil => simp [Nat.min_eq_left (Nat.le_of_lt_succ s.isLt)]
  | cons b w ih =>
    change ((lengthDFA bound target).evalFrom ⟨min (s.val+1) bound, _⟩ w).val = _
    rw [ih]
    simp only [List.length_cons]
    omega

/-- Feasibility includes arbitrary distinct lists. Equal lengths require
only the first differing bit; unequal lengths can be counted up to their maximum. -/
theorem separator_exists {x y : List Bool} (hne : x ≠ y) : ∃ k, HasSeparator x y k := by
  by_cases hl : x.length = y.length
  · obtain ⟨j,hj,hbits⟩ := exists_mismatch hl hne
    exact ⟨j+3, position_separator hj (hl ▸ hj) hbits⟩
  · let bound := max x.length y.length
    let M := lengthDFA bound x.length
    have hx : x.length ≤ bound := Nat.le_max_left _ _
    have hy : y.length ≤ bound := Nat.le_max_right _ _
    refine ⟨bound+1, Fin (bound+1), inferInstance, M, by simp, ?_, ?_⟩
    · change (M.evalFrom 0 x).val = x.length
      rw [lengthDFA_run]
      simp [Nat.min_eq_left hx]
    · change (M.evalFrom 0 y).val ≠ x.length
      rw [lengthDFA_run]
      simpa [Nat.min_eq_left hy] using Ne.symm hl

/-- Minimum number of states in a complete DFA accepting x and rejecting y.
The empty feasible set on the diagonal is assigned zero. -/
noncomputable def s (x y : List Bool) : ℕ := sInf {k : ℕ | HasSeparator x y k}

theorem s_attained {x y : List Bool} (hne : x ≠ y) : HasSeparator x y (s x y) :=
  Nat.sInf_mem (show {k : ℕ | HasSeparator x y k}.Nonempty from separator_exists hne)

theorem s_le_of_hasSeparator {x y : List Bool} {k : ℕ} (h : HasSeparator x y k) :
    s x y ≤ k := Nat.sInf_le (s := {k : ℕ | HasSeparator x y k}) h

/-- The least feasible budget is the actual cardinality of a separator. -/
theorem s_exact {x y : List Bool} (hne : x ≠ y) :
    ∃ (σ : Type) (_ : Fintype σ) (M : DFA Bool σ),
      Fintype.card σ = s x y ∧ x ∈ M.accepts ∧ y ∉ M.accepts := by
  obtain ⟨σ, inst, M, hc, hx, hy⟩ := s_attained hne
  have hmin : s x y ≤ Fintype.card σ :=
    s_le_of_hasSeparator ⟨σ, inst, M, le_rfl, hx, hy⟩
  exact ⟨σ, inst, M, le_antisymm hc hmin, hx, hy⟩

theorem s_le_iff {x y : List Bool} {k : ℕ} (hne : x ≠ y) :
    s x y ≤ k ↔ HasSeparator x y k :=
  ⟨fun h => (s_attained hne).mono h, s_le_of_hasSeparator⟩

theorem s_symm (x y : List Bool) : s x y = s y x := by
  unfold s
  congr 1
  ext k
  exact ⟨HasSeparator.swap, HasSeparator.swap⟩

@[simp] theorem s_self (x : List Bool) : s x x = 0 := by
  unfold s
  rw [show {k : ℕ | HasSeparator x x k} = ∅ by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro k ⟨_, _, _, _, hx, hn⟩
    exact hn hx, Nat.sInf_empty]

theorem s_pos {x y : List Bool} (hne : x ≠ y) : 0 < s x y := by
  obtain ⟨σ, inst, M, hK, _, _⟩ := s_attained hne
  exact (Fintype.card_pos_iff.mpr (show Nonempty σ from ⟨M.start⟩)).trans_le hK

/-- The finite maximum over all length-n binary words. The zero value on
the diagonal leaves the same maximum as the distinct pairs for positive n. -/
noncomputable def S (n : ℕ) : ℕ := by
  classical
  exact Finset.univ.sup fun w : (Fin n → Bool) × (Fin n → Bool) =>
    s (List.ofFn w.1) (List.ofFn w.2)

private theorem encoded_word {n : ℕ} (x : List Bool) (hx : x.length = n) :
    ∃ f : Fin n → Bool, List.ofFn f = x := by
  subst n
  exact ⟨x.get, List.ofFn_get x⟩

theorem s_le_S {n : ℕ} {x y : List Bool} (hx : x.length = n) (hy : y.length = n) :
    s x y ≤ S n := by
  classical
  obtain ⟨f,rfl⟩ := encoded_word x hx
  obtain ⟨g,rfl⟩ := encoded_word y hy
  exact Finset.le_sup (f := fun w : (Fin n → Bool) × (Fin n → Bool) =>
    s (List.ofFn w.1) (List.ofFn w.2)) (Finset.mem_univ (f,g))

theorem S_le_iff {n K : ℕ} : S n ≤ K ↔
    ∀ x y : List Bool, x.length = n → y.length = n → x ≠ y → HasSeparator x y K := by
  classical
  constructor
  · intro h x y hx hy hne
    exact (s_le_iff hne).1 ((s_le_S hx hy).trans h)
  · intro h
    apply Finset.sup_le
    intro w _
    by_cases heq : List.ofFn w.1 = List.ofFn w.2
    · simp [heq]
    · exact s_le_of_hasSeparator (h _ _ List.length_ofFn List.length_ofFn heq)

@[simp] theorem S_zero : S 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply S_le_iff.mpr
  intro x y hx hy hne
  simp only [List.length_eq_zero_iff] at hx hy
  exact (hne (hx.trans hy.symm)).elim

/-- At every positive length there is an actual distinct pair attaining the maximum. -/
theorem S_attained {n : ℕ} (hn : 0 < n) :
    ∃ x y : List Bool, x.length = n ∧ y.length = n ∧ x ≠ y ∧ s x y = S n := by
  classical
  let tail := List.replicate (n-1) false
  have hlen (b : Bool) : (b :: tail).length = n := by simp [tail]; omega
  have hpos : 0 < S n :=
    (s_pos (show false :: tail ≠ true :: tail by simp)).trans_le
      (s_le_S (hlen false) (hlen true))
  let size := fun w : (Fin n → Bool) × (Fin n → Bool) =>
    s (List.ofFn w.1) (List.ofFn w.2)
  obtain ⟨⟨f,g⟩, _, hmax⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty size
  change S n = s (List.ofFn f) (List.ofFn g) at hmax
  refine ⟨_, _, List.length_ofFn, List.length_ofFn, ?_, hmax.symm⟩
  intro heq
  rw [heq, s_self] at hmax
  omega

theorem S_le_real_of_forall {n : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ x y : List Bool, x.length = n → y.length = n → x ≠ y →
      ∃ k : ℕ, HasSeparator x y k ∧ (k : ℝ) ≤ b) : (S n : ℝ) ≤ b := by
  have hfloor : S n ≤ ⌊b⌋₊ := S_le_iff.mpr (by
    intro x y hx hy heq
    obtain ⟨k, hsep, hk⟩ := h x y hx hy heq
    exact hsep.mono (Nat.le_floor hk))
  exact (Nat.cast_le.mpr hfloor).trans (Nat.floor_le hb)

end SeparatingStrings
