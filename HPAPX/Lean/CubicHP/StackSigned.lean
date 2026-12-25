module

public import CubicHP.StackUnionBridge

/-! Signed lattice coordinates by canonical pairs of nonnegative unary counts. -/
@[expose] public section
namespace CubicHP.Machine.Stack

variable {U R : Type} {k : U → R} {x : U → Tape}

structure Signed (k : U → R) (x : U → Tape) (z : U → ℤ) : Prop where
  pos : Count k x (fun u => (z u).toNat)
  neg : Count k x (fun u => (-z u).toNat)

namespace Signed
variable {a b : U → ℤ}

theorem const (k : U → R) (x : U → Tape) (c : ℤ) : Signed k x (fun _ => c) :=
  ⟨.const k x c.toNat,.const k x (-c).toNat⟩

theorem diff {m n : U → ℕ} (p : Count k x m) (q : Count k x n)
    (e : ∀ u, a u = (m u : ℤ) - (n u : ℤ)) : Signed k x a :=
  ⟨(p.sub q).congr fun u => by have := e u; omega,
    (q.sub p).congr fun u => by have := e u; omega⟩

theorem add (p : Signed k x a) (q : Signed k x b) : Signed k x (fun u => a u + b u) :=
  diff (p.pos.add q.pos) (p.neg.add q.neg) fun _ => by omega

theorem sub (p : Signed k x a) (q : Signed k x b) : Signed k x (fun u => a u - b u) :=
  diff (p.pos.add q.neg) (p.neg.add q.pos) fun _ => by omega

theorem eq (p : Signed k x a) (q : Signed k x b) :
    Fast k x (fun u => [decide (a u = b u)]) := by
  apply ((p.pos.add q.neg).eq (p.neg.add q.pos)).congr
  intro u
  simp only [List.cons.injEq,and_true,decide_eq_decide]
  omega

theorem take {W : Type} {y : W → Tape} (p : Signed k x a) (f : W → U)
    (h : Fast (fun w => k (f w)) y (fun w => x (f w))) :
    Signed (fun w => k (f w)) y (fun w => a (f w)) :=
  ⟨h.trans (p.pos.pull f),h.trans (p.neg.pull f)⟩

end Signed

end CubicHP.Machine.Stack
