module

public import SquareHP.PrintArms

/-! Compute the lengths of all exterior joins, the turn and the two tails. -/
@[expose] public section
namespace SquareHP.Binary.IO
open CubicHP.Machine CubicHP.Machine.Stack Rails
variable {U R : Type} {k : U → R} {x : U → Tape}

variable {s : U → Size} {B : ∀ u, (s u).Program} {n : U → ℕ}

theorem divN (a : Count k x n) (m : ℕ) (h : 0 < m := by decide) :
    Count k x (fun u => n u / m) := a.div (Count.const k x m) (fun _ => h)

theorem modN (a : Count k x n) (m : ℕ) (h : 0 < m := by decide) :
    Count k x (fun u => n u % m) := a.modulo (Count.const k x m) (fun _ => h)

theorem Measured.base (d : Measured k x s) : Count k x (fun u => (s u).baseLink) :=
  (divN d.guards 2).pred

structure Programmed (k : U → R) (x : U → Tape) (B : ∀ u, (s u).Program) : Prop where
  size : Measured k x s
  span : Count k x (fun u => (B u).S)
  withinRow : ∀ (V : Type) (f : V → U) (z : V → Tape) (r j : V → ℕ),
    Fast (fun v => k (f v)) z (fun v => x (f v)) → Count (fun v => k (f v)) z r →
    Count (fun v => k (f v)) z j →
    Count (fun v => k (f v)) z (fun v => (B (f v)).intra (r v) (j v))

namespace Programmed
variable (d : Programmed k x B)
include d

theorem take {V : Type} (f : V → U) {z : V → Tape}
    (src : Fast (fun v => k (f v)) z (fun v => x (f v))) :
    Programmed (fun v => k (f v)) z (fun v => B (f v)) :=
  ⟨d.size.take f src,liftN d.span f src,
    fun W g y r j a => d.withinRow W (f ∘ g) y r j (a.trans (src.pull g))⟩

theorem rowLength (a : Count k x n) : Count k x (fun u => (B u).rowLength (n u)) := by
  have r := Measured.row a
  apply count_range (d.size.width r).pred (fun u => (B u).intra (Size.row (n u)))
  intro V f z i src idx
  exact d.withinRow V f z _ _ src (liftN r f src) idx

theorem E : Count k x (fun u => (B u).E) :=
  (count_range (Count.const k x 21) (fun u => (B u).rowLength)
    (fun _ f _ _ src a => (d.take f src).rowLength a)).add
    ((Count.const k x 20).mul d.size.largest)

theorem radius : Count k x (fun u => (B u).R) :=
  (Count.const k x 2).mul (d.E.succ.pow 2)

theorem outside (a : Count k x n) : Count k x (fun u => (B u).outside (n u)) := by
  let c := Count.const k x
  have i := pickN (lessN a (c 11)) ((c 2).mul a) ((c 39).sub ((c 2).mul a))
  have t := d.size.base.mul (c 118)
  have b := d.span.add ((c 2).mul t)
  have e := (c 6).mul ((d.radius.add (c 20)).sub i)
  exact pickN (a.eq (c 10)) ((c 2).mul d.radius).succ
    ((((b.add e).add (c 40)).sub ((c 2).mul i)).sub (c 2))

theorem tail : Count k x (fun u => (B u).tail) := by
  have z := count_range (Count.const k x 20) (fun u => (B u).outside)
    (fun _ f _ _ src a => (d.take f src).outside a)
  exact ((d.E.succ.add z).pow 2).succ

theorem spaced : Spaced k x (fun u => (B u).schedule.tape) := by
  apply schedule_spaced (P := fun u => (B u).schedule) d.size d.tail _ d.withinRow
  intro V f z i src a
  have v := d.take f src
  exact pickN (lessN a (Count.const _ _ 20)) (v.outside a) v.tail

end Programmed
end SquareHP.Binary.IO
