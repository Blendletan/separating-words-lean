import Mathlib.Computability.DFA
import Mathlib.Data.Fintype.Sum

namespace SeparatingStrings

/-- A complete deterministic binary automaton of at most k states accepts x and rejects y. -/
def HasSeparator (x y : List Bool) (k : ℕ) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (M : DFA Bool σ),
    Fintype.card σ ≤ k ∧ x ∈ M.accepts ∧ y ∉ M.accepts

/-- Complement the accepting set without changing any transition or state count. -/
theorem HasSeparator.swap {x y : List Bool} {k : ℕ} (h : HasSeparator x y k) :
    HasSeparator y x k := by
  obtain ⟨σ, inst, M, hc, hx, hy⟩ := h
  refine ⟨σ, inst, { M with accept := M.acceptᶜ }, hc, ?_, ?_⟩
  · exact hy
  · exact fun h => h hx

theorem hasSeparator_iff_accepts_exactly_one {x y : List Bool} {k : ℕ} :
    HasSeparator x y k ↔ ∃ (σ : Type) (_ : Fintype σ) (M : DFA Bool σ),
      Fintype.card σ ≤ k ∧ (x ∈ M.accepts ↔ y ∉ M.accepts) := by
  classical
  constructor
  · rintro ⟨σ,inst,M,hc,hx,hy⟩
    exact ⟨σ,inst,M,hc,⟨fun _ => hy, fun _ => hx⟩⟩
  · rintro ⟨σ,inst,M,hc,h⟩
    by_cases hx : x ∈ M.accepts
    · exact ⟨σ,inst,M,hc,hx,h.mp hx⟩
    · have hy : y ∈ M.accepts := by by_contra hn; exact hx (h.mpr hn)
      exact HasSeparator.swap ⟨σ,inst,M,hc,hy,hx⟩

private def positionDFA (j : ℕ) (bit : Bool) : DFA Bool (Fin (j+1) ⊕ Bool) where
  start := .inl ⟨j, by omega⟩
  step
    | .inl i, b => if i.val = 0 then .inr b else .inl ⟨i.val-1, by have := i.isLt; omega⟩
    | .inr b, _ => .inr b
  accept := {Sum.inr bit}

private theorem position_absorbs (j : ℕ) (bit b : Bool) (x : List Bool) :
    (positionDFA j bit).evalFrom (.inr b) x = .inr b := by
  induction x with
  | nil => rfl
  | cons a x ih => exact ih

private theorem position_reads (j : ℕ) (bit : Bool) (x : List Bool) (i : Fin (j+1))
    (hi : i.val < x.length) :
    (positionDFA j bit).evalFrom (.inl i) x = .inr (x.getD i.val false) := by
  induction x generalizing i with
  | nil => simp at hi
  | cons a x ih =>
    obtain ⟨k,hk⟩ := i
    cases k with
    | zero => exact position_absorbs j bit a x
    | succ k =>
      have h : k < x.length := by simpa using hi
      exact ih ⟨k, by omega⟩ h

theorem position_separator {x y : List Bool} {j : ℕ}
    (hx : j < x.length) (hy : j < y.length) (hne : x.getD j false ≠ y.getD j false) :
    HasSeparator x y (j+3) := by
  let b := x.getD j false
  let M := positionDFA j b
  refine ⟨Fin (j+1) ⊕ Bool, inferInstance, M, ?_, ?_, ?_⟩
  · simp [Fintype.card_sum]
  · rw [DFA.mem_accepts]
    change M.evalFrom (.inl ⟨j, by omega⟩) x ∈ M.accept
    rw [position_reads j b x _ hx]
    rfl
  · rw [DFA.mem_accepts]
    change ¬ M.evalFrom (.inl ⟨j, by omega⟩) y ∈ M.accept
    rw [position_reads j b y _ hy]
    simpa [M, positionDFA, b] using Ne.symm hne

end SeparatingStrings
