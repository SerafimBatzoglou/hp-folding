module

public import SquareHP.ReadAtTime

/-! Read the axes from three marked coordinates, with exact tie rules. -/
@[expose] public section
namespace SquareHP.Binary.IO
open CubicHP.Machine CubicHP.Machine.Stack Wall
variable {U R : Type} {k : U → R} {x : U → Tape}

structure Charted (k : U → R) (x : U → Tape) (A : U → Chart) : Prop where
  origin : Located k x (fun u => (A u).origin)
  first : Fast k x (fun u => [(A u).sign.1])
  second : Fast k x (fun u => [(A u).sign.2])
  swap : Fast k x (fun u => [(A u).swap])

namespace Charted
variable {p q v : U → Site} {A : U → Chart}

theorem read (h : Located k x p) (l : Located k x q) (t : Located k x v) :
    Charted k x (fun u => Chart.read (p u) (q u) (v u)) := by
  have a := (h.dy l).le (h.dx l)
  constructor
  · apply h.congr
    intro u
    unfold Chart.read
    split <;> rfl
  · apply (a.guard (ltZ l.left h.left) (ltZ h.left t.left)).congr
    intro u
    simp only [decide_eq_true_eq,Chart.read,ge_iff_le]
    split <;> rfl
  · apply (a.guard (ltZ h.right t.right) (ltZ l.right h.right)).congr
    intro u
    simp only [decide_eq_true_eq,Chart.read,ge_iff_le]
    split <;> rfl
  apply (a.guard (Fast.const k x [false]) (Fast.const k x [true])).congr
  intro u
  simp only [decide_eq_true_eq,Chart.read,ge_iff_le]
  split <;> rfl

theorem invert {a : U → ℤ} {b : U → Bool} (c : Fast k x (fun u => [b u]))
    (h : Signed k x a) : Signed k x (fun u => inward (b u) (a u)) := by
  apply (Signed.choose (p := fun u => b u = true) (by simpa using c) h.minus h).congr
  intro u
  rfl

theorem direction (d : Charted k x A) (h : Located k x p) :
    Located k x (fun u => (A u).direction (p u)) := by
  have a := invert d.first h.left
  have b := invert d.second h.right
  have c : Fast k x (fun u => [decide ((A u).swap = true)]) := by simpa using d.swap
  exact Located.choose c
    (p := fun u => (inward (A u).sign.2 (p u).2,-inward (A u).sign.1 (p u).1))
    (q := fun u => (inward (A u).sign.1 (p u).1,-inward (A u).sign.2 (p u).2))
    ⟨b,a.minus⟩ ⟨a,b.minus⟩

theorem locate (d : Charted k x A) (h : Located k x p) {a : U → ℤ} (z : Signed k x a) :
    Located k x (fun u => (A u).locate (a u) (p u)) := by
  have c : Located k x (fun u => p u - (A u).origin) :=
    ⟨h.left.sub d.origin.left,h.right.sub d.origin.right⟩
  have e := d.direction c
  exact ⟨e.left.add ((Signed.const k x 900).mul z),e.right⟩

end Charted
end SquareHP.Binary.IO
