module

public import CubicHP.Tokens

/-! Truth values from matched choices. Selecting false advances the
    second endpoint to the successor. If that successor is covered,
    it must also choose false. -/
@[expose] public section
namespace CubicHP.Clause
open Token
variable {l m : ℕ} {F : Formula l m} {C : Cycle F}
  {M : Finset (Fin (triples l))}

def assignment (F : Formula l m) (M : Finset (Fin (triples l))) (v : Fin m) : Bit :=
  if ∃ i, F.var i = v ∧ serial (choice i 1) ∈ M then 1 else 0

def Whole (F : Formula l m) (M : Finset (Fin (triples l))) (v : Fin m) :=
  ∀ i, F.var i = v → ∃ b, serial (choice i b) ∈ M

theorem component (C : Cycle F) (i : Occ l) (k : ℕ) :
    F.var (C.next^[k] i) = F.var i := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',C.same,ih]

theorem propagate_false (h : Patch.Matching (system C) M) {i : Occ l}
    (full : Whole F M (F.var i)) (a : serial (choice i 0) ∈ M) (k : ℕ) :
    serial (choice (C.next^[k] i) 0) ∈ M := by
  induction k with
  | zero => exact a
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨b,hb⟩ := full _ ((C.same _).trans (component C i k))
    by_cases eq : b = 1
    · subst b
      have same := h 1 ih hb (by simp only [second_eq]; rfl)
      exact ((by decide : (0 : Bit) ≠ 1) (Token.choice.inj (serial.injective same)).2).elim
    · rwa [(show ∀ x : Bit, x ≠ 1 → x = 0 by decide) b eq] at hb

theorem truth (h : Patch.Matching (system C) M) {i : Occ l} {b : Bit}
    (full : Whole F M (F.var i)) (a : serial (choice i b) ∈ M) :
    assignment F M (F.var i) = b := by
  unfold assignment
  split
  · rename_i found
    by_contra ne
    have eq : b = 0 := (show ∀ x : Bit, 1 ≠ x → x = 0 by decide) b ne
    subst b
    obtain ⟨j,s,mj⟩ := found
    obtain ⟨k,rfl⟩ := C.orbit _ _ s.symm
    have m0 := propagate_false h full a k
    have same := h 0 m0 mj (by simp only [first_eq]; rfl)
    exact (by decide : (0 : Bit) ≠ 1) (Token.choice.inj (serial.injective same)).2
  · rename_i no
    by_contra ne
    have eq : b = 1 := (show ∀ x : Bit, 0 ≠ x → x = 1 by decide) b ne
    subst b
    exact no ⟨i,rfl,a⟩

end CubicHP.Clause
