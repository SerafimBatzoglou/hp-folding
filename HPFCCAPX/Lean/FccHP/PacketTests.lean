module

public import FccHP.TestGroups

/-! Lift the two-row classification to any test of any bit of a
packet, preserving its actual word indices. -/
@[expose] public section
namespace FccHP.Seven
open Alphabet
variable {bits : ℕ} {pos : 0 < bits} {w : Word} {l m r s t o e a b c d i j : ℕ}
  {A B C : ℕ → Idx w} {x y : Idx w} {xs ys : List (Tag (period bits))}
variable {role : Role} {low high : Idx w → Prop}

theorem group_bits {n : ℕ} (hn : 0 < n) (x : Fin n → List (Tag (period bits)))
    (pred : Fin n → ℕ → Role → Prop)
    (each : ∀ i, Group pos (s+108*i.val) (s+108*i.val+108) (x i) (pred i)) :
    Group pos s (s+108*n) (List.ofFn x).flatten (fun j a => ∃ i, pred i j a) := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    rw [List.ofFn_succ,List.flatten_cons]
    have start : Group pos s (s+108) (x 0) (pred 0) := by simpa using each 0
    by_cases e : n = 0
    · subst n
      rw [List.ofFn_zero,List.flatten_nil,List.append_nil]
      refine ⟨start.read,?_⟩
      rintro j a ⟨i,h⟩
      rw [show i = 0 by omega] at h
      exact start.events _ _ h
    have rest := ih (s := s+108) (by omega) (fun i => x i.succ) (fun i => pred i.succ) (by
      intro i
      have p := each i.succ
      rw [show s+108*i.succ.val = s+108+108*i.val by rw [Fin.val_succ]; omega] at p
      exact p)
    rw [show s+108*(n+1) = s+108+108*n by omega]
    have both := start.append rest (by omega) (by omega)
    refine ⟨both.read,?_⟩
    rintro j a ⟨i,h⟩
    apply both.events
    cases i using Fin.cases with
    | zero => exact .inl h
    | succ i => exact .inr ⟨i,h⟩

theorem packet_cut (act : Actions bits) (z : Fin bits) (t : Test) :
    AtCut pos (cut z t) (act z t) (packet pos act) := by
  have group := group_bits (s := 0) (pos := pos) pos
    (fun i => bitWord pos (108*i.val) (act i))
    (fun i j a => ∃ u, j = cut i u ∧ a = act i u) (by
      intro i
      rw [Nat.zero_add]
      have bound : 108*i.val+108 ≤ 108*bits := by omega
      refine ⟨decode_bit _ bound,?_⟩
      rintro j a ⟨v,rfl,rfl⟩
      exact ⟨by unfold cut; omega,by
        have small : v.index < 6 := by cases v with
          | A b | B b | C b => cases b <;> decide
        unfold cut; omega,bit_cut _ bound _⟩)
  exact (group.events _ _ ⟨z,t,rfl,rfl⟩).2.2

end FccHP.Seven
