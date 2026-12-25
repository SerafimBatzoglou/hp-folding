module

public import FccHP.Donation

/-! The six tests of one bit, in manuscript order. -/
@[expose] public section
namespace FccHP.Seven

inductive Test where
  | A (i : Bool)
  | B (i : Bool)
  | C (i : Bool)
  deriving DecidableEq, Repr

def Test.index : Test → ℕ
  | .A i => i.toNat
  | .B i => 2+i.toNat
  | .C i => 4+i.toNat

/-- Last row of unit 0. Its outgoing crossing is cut 1. -/
def cut {bits : ℕ} (z : Fin bits) (t : Test) := 108*z.val+18*t.index+2

theorem cut_inside {bits : ℕ} (z : Fin bits) (t : Test) : cut z t+1 < 108*bits := by
  have small : t.index < 6 := by cases t with
    | A b | B b | C b => cases b <;> decide
  unfold cut
  omega

def ask (a c : Bool) : Test → Prop
  | .A i => i = a
  | .B _ => True
  | .C i => i = c

def left (a b : Bool) : Test → Prop
  | .A i => i = a
  | .B i => i = b
  | .C _ => False

def right (b c : Bool) : Test → Prop
  | .A _ => False
  | .B i => i = !b
  | .C i => i = c

theorem compare_bits {a b c x y z : Bool} :
    (∀ t, ask a c t → left x b t ∨ right y z t) ↔ a = x ∧ b = y ∧ c = z := by
  constructor
  · intro g
    have aa : a = x ∨ False := g (.A a) rfl
    have cc : False ∨ c = z := g (.C c) rfl
    have bb : (!b) = b ∨ (!b) = (!y) := g (.B (!b)) trivial
    exact ⟨aa.resolve_right id,by cases b <;> cases y <;> simp_all,cc.resolve_left id⟩
  · rintro ⟨rfl,rfl,rfl⟩ t h
    cases t with
    | A _ => exact .inl h
    | B i => cases b <;> cases i <;> simp [left,right]
    | C _ => exact .inr h

theorem exclusive (a b c : Bool) (t : Test) :
    (left a b t → ask a c t ∧ ¬right b c t) ∧ (right b c t → ask a c t ∧ ¬left a b t) := by
  cases t with
  | A i | B i | C i => cases b <;> simp [left,right,ask]

end FccHP.Seven
