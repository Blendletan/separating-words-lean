import SeparatingStrings.Separator
import SeparatingStrings.Words
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.GetD

namespace SeparatingStrings

namespace ModularCounter

private def offset (p i c : ℕ) : ℕ := (c + (p-i)) % p

private theorem offset_at {p i a k : ℕ} (hi : i < p) (ha : a % p = i) (hk : k < p) :
    offset p i ((a+k) % p) = k := by
  have hzero : (a+(p-i)) % p = 0 := by
    rw [← Nat.mod_add_mod a p (p-i), ha, show i+(p-i) = p by omega, Nat.mod_self]
  unfold offset
  rw [Nat.mod_add_mod, show a+k+(p-i) = a+(p-i)+k by omega,
    ← Nat.mod_add_mod (a+(p-i)) p k, hzero, Nat.zero_add, Nat.mod_eq_of_lt hk]

private def matchesAt (x : List Bool) (w : ℕ → Bool) (a k : ℕ) : Prop :=
  ∀ j < k, x.getD (a+j) false = w j

private theorem matches_succ {x : List Bool} {w : ℕ → Bool} {a k : ℕ} :
    matchesAt x w a (k+1) ↔ matchesAt x w a k ∧ x.getD (a+k) false = w k := by
  constructor
  · intro h
    exact ⟨fun j hj => h j (by omega), h k (by omega)⟩
  · rintro ⟨h, last⟩ j hj
    by_cases e : j=k
    · simpa [e] using last
    · exact h j (by omega)

-- Before reading position t, some nonempty proper prefix is still matching.
private def pending (x : List Bool) (w : ℕ → Bool) (L p i t : ℕ) : Prop :=
  ∃ a k, a+k=t ∧ a%p=i ∧ 0<k ∧ k<L ∧ matchesAt x w a k

-- After reading position t, the candidate matches through its current bit.
private def live (x : List Bool) (w : ℕ → Bool) (L p i t : ℕ) : Prop :=
  ∃ a k, a+k=t ∧ a%p=i ∧ k<L ∧ matchesAt x w a (k+1)

private def finished (x : List Bool) (w : ℕ → Bool) (L p i t : ℕ) : Prop :=
  ∃ a, a+L=t+1 ∧ a%p=i ∧ matchesAt x w a L

private theorem live_iff {x : List Bool} {w : ℕ → Bool} {L p i t : ℕ}
    (hL : 0<L) (hLp : L<p) (hi : i<p) :
    live x w L p i t ↔ (t%p=i ∨ pending x w L p i t) ∧
      x.getD t false = w (offset p i (t%p)) := by
  constructor
  · rintro ⟨a,k,rfl,ha,hk,hm⟩
    obtain ⟨hold,hbit⟩ := matches_succ.mp hm
    refine ⟨?_, by rwa [offset_at hi ha (by omega)]⟩
    by_cases hz : k=0
    · left
      simpa [hz] using ha
    · exact Or.inr ⟨a,k,rfl,ha,by omega,hk,hold⟩
  · rintro ⟨hstart|⟨a,k,rfl,ha,_,hk,hm⟩,hbit⟩
    · have h0 := offset_at (a:=t) (k:=0) hi hstart (by omega)
      simp only [Nat.add_zero] at h0
      refine ⟨t,0,by omega,hstart,hL,matches_succ.mpr ⟨?_,?_⟩⟩
      · intro j hj
        omega
      · simpa [h0] using hbit
    · rw [offset_at hi ha (by omega)] at hbit
      exact ⟨a,k,rfl,ha,hk,matches_succ.mpr ⟨hm,hbit⟩⟩

private theorem pending_succ {x : List Bool} {w : ℕ → Bool} {L p i t : ℕ}
    (hLp : L<p) (hi : i<p) :
    pending x w L p i (t+1) ↔ live x w L p i t ∧ offset p i (t%p)+1<L := by
  constructor
  · rintro ⟨a,k,hak,ha,hk,hkL,hm⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have ht : a+k=t := by omega
    subst t
    exact ⟨⟨a,k,rfl,ha,by omega,hm⟩, by rwa [offset_at hi ha (by omega)]⟩
  · rintro ⟨⟨a,k,rfl,ha,hk,hm⟩,hcut⟩
    rw [offset_at hi ha (by omega)] at hcut
    exact ⟨a,k+1,by omega,ha,by omega,hcut,hm⟩

private theorem finished_iff {x : List Bool} {w : ℕ → Bool} {L p i t : ℕ}
    (hL : 0<L) (hLp : L<p) (hi : i<p) :
    finished x w L p i t ↔ live x w L p i t ∧ offset p i (t%p)+1=L := by
  constructor
  · rintro ⟨a,ht,ha,hm⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
    have ht' : a+k=t := by omega
    subst t
    exact ⟨⟨a,k,rfl,ha,by omega,hm⟩, by rw [offset_at hi ha (by omega)]⟩
  · rintro ⟨⟨a,k,rfl,ha,hk,hm⟩,hcut⟩
    rw [offset_at hi ha (by omega)] at hcut
    exact ⟨a,by omega,ha,hcut ▸ hm⟩

private noncomputable def ends (x : List Bool) (w : ℕ → Bool) (L p i t : ℕ) : ℕ := by
  classical
  exact ((Finset.range t).filter (finished x w L p i)).card

open Classical in
private theorem ends_succ (x : List Bool) (w : ℕ → Bool) (L p i t : ℕ) :
    ends x w L p i (t+1) = ends x w L p i t + if finished x w L p i t then 1 else 0 := by
  classical
  by_cases h : finished x w L p i t <;> simp [ends, Finset.range_add_one, Finset.filter_insert, h]

private theorem ends_length (x : List Bool) (w : ℕ → Bool) (L p i : ℕ) (hL : 0<L) :
    ends x w L p i x.length =
    ((occurrences x L w).filter (fun a => a%p=i)).card := by
  classical
  symm
  unfold ends
  apply Finset.card_bij (fun a _ => a+L-1)
  · intro a ha
    obtain ⟨ha,hr⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb,hm⟩ := mem_occurrences.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),a,by omega,hr,hm⟩
  · intro a _ b _ h
    omega
  · intro t ht
    obtain ⟨ht, a, he, hr, hm⟩ := Finset.mem_filter.mp ht
    have hlen := Finset.mem_range.mp ht
    exact ⟨a,Finset.mem_filter.mpr ⟨mem_occurrences.mpr ⟨by omega,hm⟩,hr⟩,by omega⟩

private abbrev State (p q : ℕ) := Fin p × Bool × Fin q

private def readBit (w : ℕ → Bool) (L p i q : ℕ) (hp : 0<p) (hq : 0<q)
    (s : State p q) (b : Bool) : State p q :=
  let k := offset p i s.1.val
  let ok := (s.1.val=i ∨ s.2.1=true) ∧ b=w k
  (⟨(s.1.val+1)%p,Nat.mod_lt _ hp⟩, decide (ok ∧ k+1<L),
    ⟨(s.2.2.val+(if ok ∧ k+1=L then 1 else 0))%q,Nat.mod_lt _ hq⟩)

private def machine (w : ℕ → Bool) (L p i q : ℕ) (hp : 0<p) (hq : 0<q)
    (target : ℕ) : DFA Bool (State p q) where
  start := (⟨0,hp⟩,false,⟨0,hq⟩)
  step := readBit w L p i q hp hq
  accept := {s | s.2.2.val=target}

open Classical in
private noncomputable def semanticState (x : List Bool) (w : ℕ → Bool) (L p i q t : ℕ)
    (hp : 0<p) (hq : 0<q) : State p q :=
  (⟨t%p,Nat.mod_lt _ hp⟩,decide (pending x w L p i t),
   ⟨ends x w L p i t % q,Nat.mod_lt _ hq⟩)

private theorem read_semantic (x : List Bool) (w : ℕ → Bool) (L p i q t : ℕ)
    (hL : 0<L) (hLp : L<p) (hi : i<p) (hp : 0<p) (hq : 0<q) :
    readBit w L p i q hp hq (semanticState x w L p i q t hp hq) (x.getD t false) =
      semanticState x w L p i q (t+1) hp hq := by
  classical
  have hl := live_iff (x:=x) (w:=w) (t:=t) hL hLp hi
  have hpend := pending_succ (x:=x) (w:=w) (t:=t) hLp hi
  have hend := finished_iff (x:=x) (w:=w) (t:=t) hL hLp hi
  apply Prod.ext
  · apply Fin.ext
    exact Nat.mod_add_mod _ _ _
  · apply Prod.ext
    · simp only [readBit,semanticState,decide_eq_true_eq, ← hl, ← hpend]
    · apply Fin.ext
      simp only [readBit,semanticState,decide_eq_true_eq, ← hl, ← hend,
        Nat.mod_add_mod,ends_succ]

private theorem eval_semantic (x : List Bool) (w : ℕ → Bool) (L p i q target : ℕ)
    (hL : 0<L) (hLp : L<p) (hi : i<p) (hp : 0<p) (hq : 0<q) :
    (machine w L p i q hp hq target).eval x = semanticState x w L p i q x.length hp hq := by
  classical
  have hprefix (t : ℕ) (ht : t ≤ x.length) :
      (machine w L p i q hp hq target).eval (x.take t) = semanticState x w L p i q t hp hq := by
    induction t with
    | zero =>
      have hempty : ¬ pending x w L p i 0 := by
        rintro ⟨a,k,h,_,hk,_⟩
        omega
      simp [semanticState, machine, ends, hempty]
    | succ t ih =>
      have hlt : t < x.length := by omega
      rw [List.take_succ_eq_append_getElem hlt, DFA.eval_append_singleton, ih (by omega),
        ← List.getD_eq_getElem x false hlt]
      exact read_semantic x w L p i q t hL hLp hi hp hq
  simpa using hprefix x.length (Nat.le_refl _)

end ModularCounter

open ModularCounter in
/-- Count width-L occurrences starting in a single congruence class, modulo q. -/
theorem modular_occurrence_separator (x y : List Bool) (L p i q : ℕ) (w : ℕ → Bool)
    (hL : 0<L) (hLp : L<p) (hi : i<p) (hq : 0<q)
    (hd : ((occurrences x L w).filter (fun a => a%p=i)).card % q ≠
      ((occurrences y L w).filter (fun a => a%p=i)).card % q) :
    HasSeparator x y (2*p*q) := by
  have hp : 0<p := by omega
  let target := ends x w L p i x.length % q
  refine ⟨State p q,inferInstance,machine w L p i q hp hq target,?_,?_,?_⟩
  · simp [State,Fintype.card_prod,Nat.mul_left_comm,Nat.mul_comm]
  · rw [DFA.mem_accepts,eval_semantic x w L p i q target hL hLp hi hp hq]
    rfl
  · rw [DFA.mem_accepts,eval_semantic y w L p i q target hL hLp hi hp hq]
    change ends y w L p i y.length % q ≠ ends x w L p i x.length % q
    rw [ends_length _ _ _ _ _ hL,ends_length _ _ _ _ _ hL]
    exact Ne.symm hd

end SeparatingStrings
