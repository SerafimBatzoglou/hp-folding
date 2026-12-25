module

public import FccHP.EmitTest

/-! Carry all distinguished cuts under concatenation. A group
records a finite set of test starts by a predicate. -/
@[expose] public section
namespace FccHP.Seven
open Alphabet
variable {bits : ℕ} {pos : 0 < bits} {w : Word} {l m r s t o e a b c d i j : ℕ}
  {A B C : ℕ → Idx w} {x y : Idx w} {xs ys : List (Tag (period bits))}
variable {role : Role} {low high : Idx w → Prop}

structure Group (pos : 0 < bits) (l r : ℕ) (xs : List (Tag (period bits)))
    (pred : ℕ → Role → Prop) : Prop where
  read : Decodes pos l r xs
  events : ∀ i a, pred i a → l ≤ i ∧ i+1 < r ∧ AtCut pos i a xs

theorem Group.append {p q : ℕ → Role → Prop} (u : Group pos l m xs p)
    (v : Group pos m r ys q) (lo : l ≤ m) (hi : m ≤ r) :
    Group pos l r (xs++ys) (fun i a => p i a ∨ q i a) := by
  refine ⟨Decodes.append u.read v.read,?_⟩
  rintro i a (e|e)
  · obtain ⟨x,y,h⟩ := u.events i a e
    exact ⟨x,by omega,cut_left u.read v.read x y h⟩
  · obtain ⟨x,y,h⟩ := v.events i a e
    exact ⟨by omega,y,cut_right u.read v.read x y h⟩

theorem test_group (a : Role) (top : s+18 ≤ 108*bits) :
    Group pos s (s+18) (testWord pos s a) (fun i b => i = s+2 ∧ b = a) := by
  refine ⟨decode_test a top,?_⟩
  rintro i b ⟨rfl,rfl⟩
  exact ⟨by omega,by omega,test_cut _ top⟩

theorem bit_cut (act : Test → Role) (top : s+108 ≤ 108*bits) (t : Test) :
    AtCut pos (s+18*t.index+2) (act t) (bitWord pos s act) := by
  have x := test_group (pos := pos) (s := s) (act (.A false)) (by omega)
  have y := x.append (test_group (act (.A true)) (by omega)) (by omega) (by omega)
  have z := y.append (test_group (act (.B false)) (by omega)) (by omega) (by omega)
  have u := z.append (test_group (act (.B true)) (by omega)) (by omega) (by omega)
  have v := u.append (test_group (act (.C false)) (by omega)) (by omega) (by omega)
  have d := v.append (test_group (act (.C true)) top) (by omega) (by omega)
  apply (d.events _ _ _).2.2
  cases t with
  | A b | B b | C b => cases b <;> simp [Test.index,Nat.add_assoc]

end FccHP.Seven
