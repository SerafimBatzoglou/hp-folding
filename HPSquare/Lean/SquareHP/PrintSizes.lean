module

public import SquareHP.PrintTape

/-! Unary measurements of the matching instance and all physical rows. -/
@[expose] public section
namespace SquareHP.Binary.IO
open CubicHP.Machine CubicHP.Machine.Stack Rails
variable {U R : Type} {k : U → R} {x : U → Tape}

variable {n m : U → ℕ} {p q : U → Prop} [∀ u, Decidable (p u)] [∀ u, Decidable (q u)]

theorem pickN (t : Fast k x (fun u => [decide (p u)])) (a : Count k x n) (b : Count k x m) :
    Count k x (fun u => if p u then n u else m u) := by
  simpa only [decide_eq_true_eq] using Count.choose t a b

theorem lessN (a : Count k x n) (b : Count k x m) :
    Fast k x (fun u => [decide (n u < m u)]) := by
  apply (a.succ.le b).congr
  intro u
  simp only [Nat.succ_le_iff]

theorem bothT (a : Fast k x (fun u => [decide (p u)]))
    (b : Fast k x (fun u => [decide (q u)])) :
    Fast k x (fun u => [decide (p u ∧ q u)]) := by
  apply (a.andBits b).congr
  intro u
  simp only [List.cons.injEq,and_true]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,Bool.and_eq_true]

theorem eitherT (a : Fast k x (fun u => [decide (p u)]))
    (b : Fast k x (fun u => [decide (q u)])) :
    Fast k x (fun u => [decide (p u ∨ q u)]) := by
  apply (a.orBits b).congr
  intro u
  simp only [List.cons.injEq,and_true]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,Bool.or_eq_true]

theorem intervalT (a : Count k x n) (l h : ℕ) :
    Fast k x (fun u => [decide (l ≤ n u ∧ n u ≤ h)]) :=
  bothT ((Count.const k x l).le a) (a.le (Count.const k x h))

theorem liftN (a : Count k x n) {V : Type} (f : V → U) {z : V → Tape}
    (src : Fast (fun v => k (f v)) z (fun v => x (f v))) :
    Count (fun v => k (f v)) z (fun v => n (f v)) := src.trans (a.pull f)

theorem Described.take {A : U → Instance} (d : Described k x A)
    {V : Type} (f : V → U) {z : V → Tape}
    (src : Fast (fun v => k (f v)) z (fun v => x (f v))) :
    Described (fun v => k (f v)) z (fun v => A (f v)) :=
  ⟨liftN d.classes f src,liftN d.rows f src,
    fun W g y i a => d.lookup W (f ∘ g) y i (a.trans (src.pull g))⟩

structure Measured (k : U → R) (x : U → Tape) (s : U → Size) : Prop where
  m : Count k x (fun u => (s u).m)
  q : Count k x (fun u => (s u).q)

theorem Described.size {A : U → Instance} (d : Described k x A) :
    Measured k x (fun u => (A u).s) := ⟨d.rows,d.classes⟩

namespace Measured
variable {s : U → Size} (d : Measured k x s)
include d

theorem take {V : Type} (f : V → U) {z : V → Tape}
    (src : Fast (fun v => k (f v)) z (fun v => x (f v))) :
    Measured (fun v => k (f v)) z (fun v => s (f v)) :=
  ⟨liftN d.m f src,liftN d.q f src⟩

theorem groups : Count k x (fun u => (s u).groups) :=
  ((Count.const k x 40).mul d.m).sub ((Count.const k x 15).mul d.q)

theorem mobile : Count k x (fun u => (s u).mobile) :=
  (Count.const k x 3).mul ((Count.const k x 39).add ((Count.const k x 33).mul d.groups))

theorem anchor : Count k x (fun u => (s u).anchor) := (Count.const k x 171).mul d.mobile

theorem guards : Count k x (fun u => (s u).guards) := (Count.const k x 1000).mul d.anchor

theorem largest : Count k x (fun u => (s u).largest) := d.guards.add d.anchor

theorem width (a : Count k x n) : Count k x (fun u => (s u).width (n u)) :=
  d.guards.add (pickN (eitherT (intervalT a 4 8) (intervalT a 16 20)) d.anchor
    (pickN (intervalT a 10 14) d.mobile (Count.const k x 0)))

omit d in
theorem row (a : Count k x n) : Count k x (fun u => Size.row (n u)) :=
  let t := (Count.const k x 2).mul a
  pickN (lessN a (Count.const k x 11)) t ((Count.const k x 41).sub t)

theorem start (a : Count k x n) : Count k x (fun u => (s u).start (n u)) :=
  count_range a (fun u i => (s u).width (Size.row i))
    (fun _ f _ _ src idx => (d.take f src).width (row idx))

theorem total : Count k x (fun u => (s u).firstH + (s u).secondH) :=
  (d.start (Count.const k x 21)).congr (fun u => (s u).all_count)

end Measured
end SquareHP.Binary.IO
