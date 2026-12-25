module

public import FccHP.VerifierExact

/-! Topologically ordered Boolean circuits of fan-in two with a designated output wire. -/
@[expose] public section
namespace FccHP.Verifier
open Iterate Protect
variable {V I X Y : Type} {n t N : ℕ}

abbrev Wire (t n : ℕ) := Fin t ⊕ Fin n

def earlier (i : Fin n) : Wire t n → Prop
  | .inl _ => True
  | .inr j => j.val < i.val

structure Circuit (t n : ℕ) where
  left : Fin n → Wire t n
  right : Fin n → Wire t n
  op : Fin n → Bool → Bool → Bool
  out : Wire t n
  left_lt : ∀ i, earlier i (left i)
  right_lt : ∀ i, earlier i (right i)

namespace Circuit
variable (C : Circuit t n)

def compute (f : Wire t n → Bool) (i : Fin n) :=
  C.op i (f (C.left i)) (f (C.right i))

def values (w : Bits t) (v : _root_.Vector Bool n) : Wire t n → Bool :=
  Sum.elim w v.get

def build (w : Bits t) : ℕ → _root_.Vector Bool n
  | 0 => .replicate n false
  | k+1 =>
    let v := build w k
    if h : k < n then v.set k (C.compute (values w v) ⟨k,h⟩) else v

def state (w : Bits t) := values w (C.build w n)

def accept (w : Bits t) := C.state w C.out

theorem changed (w : Bits t) (k : ℕ) (h : k < n) (i : Fin n) :
    values w (C.build w (k+1)) (.inr i) =
      if k = i.val then C.compute (values w (C.build w k)) ⟨k,h⟩
      else values w (C.build w k) (.inr i) := by
  rw [build]
  simp only [dite_eq_left h]
  exact _root_.Vector.getElem_set h i.isLt

theorem earlier_same (w : Bits t) (k : ℕ) (h : k < n) (i : Fin n) (le : i.val ≤ k)
    (x : Wire t n) (hx : earlier i x) :
    values w (C.build w (k+1)) x = values w (C.build w k) x := by
  cases x with
  | inl j => rfl
  | inr j =>
    change j.val < i.val at hx
    rw [C.changed w k h j,ite_eq_right (by omega)]

end Circuit
end FccHP.Verifier
