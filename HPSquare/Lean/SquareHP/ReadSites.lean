module

public import SquareHP.PrintWord

/-! Computing square sites and coordinate comparisons on the stack machine. -/
@[expose] public section
namespace SquareHP.Binary.IO
open CubicHP.Machine CubicHP.Machine.Stack Rails
variable {U R : Type} {k : U → R} {x : U → Tape}

variable {a b : U → ℤ}

theorem maxZ (h : Signed k x a) (l : Signed k x b) :
    Signed k x (fun u => max (a u) (b u)) :=
  (Signed.choose (h.le l) l h).congr fun _ => max_def _ _ |>.symm

theorem minZ (h : Signed k x a) (l : Signed k x b) :
    Signed k x (fun u => min (a u) (b u)) :=
  (Signed.choose (h.le l) h l).congr fun _ => min_def _ _ |>.symm

theorem ltZ (h : Signed k x a) (l : Signed k x b) :
    Fast k x (fun u => [decide (a u < b u)]) := by
  apply ((h.add (Signed.const k x 1)).le l).congr
  intro u
  simp only [List.cons.injEq,and_true,decide_eq_decide]
  omega

structure Located (k : U → R) (x : U → Tape) (p : U → Site) : Prop where
  left : Signed k x (fun u => (p u).1)
  right : Signed k x (fun u => (p u).2)

namespace Located
variable {p q : U → Site}

theorem const (k : U → R) (x : U → Tape) (v : Site) : Located k x (fun _ => v) :=
  ⟨.const _ _ _,.const _ _ _⟩

theorem take (h : Located k x p) {V : Type} (f : V → U) {z : V → Tape}
    (src : Fast (fun v => k (f v)) z (fun v => x (f v))) :
    Located (fun v => k (f v)) z (fun v => p (f v)) :=
  ⟨h.left.take f src,h.right.take f src⟩

theorem congr (h : Located k x p) (e : ∀ u, p u = q u) : Located k x q := funext e ▸ h

theorem choose {r : U → Prop} [∀ u, Decidable (r u)]
    (t : Fast k x (fun u => [decide (r u)])) (h : Located k x p) (l : Located k x q) :
    Located k x (fun u => if r u then p u else q u) :=
  ⟨(Signed.choose t h.left l.left).congr fun _ => by split <;> rfl,
    (Signed.choose t h.right l.right).congr fun _ => by split <;> rfl⟩

theorem eq (h : Located k x p) (l : Located k x q) :
    Fast k x (fun u => [decide (p u = q u)]) := by
  apply (bothT (h.left.eq l.left) (h.right.eq l.right)).congr
  intro u
  simp only [Prod.ext_iff]

theorem direction (h : Located k x p) : Fast k x (fun u => [decide (p u ∈ dirs)]) := by
  let c := const k x
  apply (eitherT (h.eq (c (1,0))) (eitherT (h.eq (c (-1,0)))
    (eitherT (h.eq (c (0,1))) (h.eq (c (0,-1)))))).congr
  intro u
  simp only [dirs,Finset.mem_insert,Finset.mem_singleton]

theorem dx (h : Located k x p) (l : Located k x q) :
    Signed k x (fun u => max ((q u).1-(p u).1) ((p u).1-(q u).1)) :=
  maxZ (l.left.sub h.left) (h.left.sub l.left)

theorem dy (h : Located k x p) (l : Located k x q) :
    Signed k x (fun u => max ((q u).2-(p u).2) ((p u).2-(q u).2)) :=
  maxZ (l.right.sub h.right) (h.right.sub l.right)

theorem distance (h : Located k x p) (l : Located k x q) :
    Signed k x (fun u => supDist (p u) (q u)) := maxZ (l.dx h) (l.dy h)

theorem axis (h : Located k x p) (l : Located k x q) :
    Located k x (fun u => readAxis (p u) (q u)) :=
  let c := const k x
  choose ((h.dy l).le (h.dx l))
    (choose (h.left.le l.left) (c (1,0)) (c (-1,0)))
    (choose (h.right.le l.right) (c (0,1)) (c (0,-1)))

theorem translate (h : Located k x p) (l : Located k x q) (z : Signed k x a) :
    Located k x (fun u => shift (p u) (q u) (a u)) :=
  ⟨h.left.add (z.mul l.left),h.right.add (z.mul l.right)⟩

end Located
end SquareHP.Binary.IO
