module
public import TriAPX.SingleTime

/-! Signed arithmetic with unary magnitudes. Magnitude bounds follow
from the program proofs, even at the large constants used here. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack

structure Signed {U R : Type} (k : U → R) (x : U → Tape) (a : U → ℤ) : Prop where
  pos : Count k x (fun u => (a u).toNat)
  neg : Count k x (fun u => (-(a u)).toNat)

namespace Signed
variable {U V R : Type} {k : U → R} {x : U → Tape} {a b : U → ℤ} {n m : U → ℕ}

theorem const (k : U → R) (x : U → Tape) (a : ℤ) : Signed k x (fun _ => a) :=
  ⟨.const _ _ _,.const _ _ _⟩

theorem pull (h : Signed k x a) {f : V → U} {z : V → Tape}
    (src : Fast (fun v => k (f v)) z (fun v => x (f v))) :
    Signed (fun v => k (f v)) z (fun v => a (f v)) :=
  ⟨Pins.count_from h.pos src,Pins.count_from h.neg src⟩

theorem congr (h : Signed k x a) (e : ∀ u, a u = b u) : Signed k x b := funext e ▸ h

theorem nat (p : Count k x n) : Signed k x (fun u => (n u : ℤ)) :=
  ⟨p,(Count.const k x 0).congr (fun _ => by omega)⟩

theorem pair (p : Count k x n) (q : Count k x m)
    (e : ∀ u, a u = (n u : ℤ) - m u) : Signed k x a :=
  ⟨(p.sub q).congr (fun u => by have := e u; omega),
   (q.sub p).congr (fun u => by have := e u; omega)⟩

theorem flip (h : Signed k x a) : Signed k x (fun u => -a u) :=
  ⟨h.neg,h.pos.congr fun _ => by rw [neg_neg]⟩

theorem add (h : Signed k x a) (g : Signed k x b) : Signed k x (fun u => a u+b u) :=
  pair (h.pos.add g.pos) (h.neg.add g.neg) (fun _ => by omega)

theorem sub (h : Signed k x a) (g : Signed k x b) : Signed k x (fun u => a u-b u) :=
  (h.add g.flip).congr fun _ => (sub_eq_add_neg _ _).symm

theorem mul (h : Signed k x a) (g : Signed k x b) : Signed k x (fun u => a u*b u) := by
  apply pair ((h.pos.mul g.pos).add (h.neg.mul g.neg))
    ((h.pos.mul g.neg).add (h.neg.mul g.pos))
  intro u
  push_cast
  have e (z : ℤ) : (z.toNat : ℤ)-(-z).toNat = z := by omega
  calc
    _ = ((a u).toNat - ((-a u).toNat : ℤ))*((b u).toNat - ((-b u).toNat : ℤ)) :=
      congrArg₂ (· * ·) (e _).symm (e _).symm
    _ = _ := by ring

theorem pow (h : Signed k x a) (d : ℕ) : Signed k x (fun u => a u ^ d) := by
  induction d with
  | zero => exact (const k x 1).congr fun _ => (pow_zero _).symm
  | succ n ih => exact (ih.mul h).congr fun _ => (pow_succ _ _).symm

theorem choose {d : U → Bool} (h : Fast k x (fun u => [d u]))
    (p : Signed k x a) (q : Signed k x b) : Signed k x (fun u => if d u then a u else b u) :=
  ⟨(Count.choose h p.pos q.pos).congr (fun _ => by split <;> rfl),
    (Count.choose h p.neg q.neg).congr (fun _ => by split <;> rfl)⟩

theorem half (h : Signed k x a) : Signed k x (fun u => a u / 2) :=
  ⟨(h.pos.div (.const _ _ 2) (fun _ => by decide)).congr fun _ => by omega,
    (h.neg.succ.div (.const _ _ 2) (fun _ => by decide)).congr fun _ => by omega⟩

end Signed
end TriAPX.Program
