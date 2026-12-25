module

public import CubicHP.TrackSuffix

/-! Compute the hook, the two vertical parts, and the shared-ray
composition using the existing bit-machine primitives. -/
@[expose] public section
namespace CubicHP.Ratio.Cost
open Slide Weave CubicHP.Machine.Stack

variable {U : Type} {x : U → Bits} {h t d i k : U → ℕ} {s : U → Board} {f g : U → Line}

theorem Num.descent (m : Num x h) (j : Num x i) :
    Location x (fun u => Board.descent (h u) (i u)) :=
  (j.lt (m.div (Num.lit _ 2))).loc (.xyz (.const _ 0) (.const _ 0) j.signed.neg)
    ((j.lt (m.sub (Num.lit _ 1))).loc (.xyz (.const _ 0) (.const _ 1)
      ((j.signed.add (.const _ 1)).sub m.signed)) (.const _ (1,1,-1)))

theorem Num.ground (m : Num x h) (j : Num x i) :
    Location x (fun u => Board.ground (h u) (i u)) := by
  have p := Num.hook (m.div (Num.lit _ 2)) j
  exact .xyz ((Signed.const _ 1).add p.first) p.second p.third

theorem Num.ascent (m : Num x t) (b : Num x d) (j : Num x i) :
    Location x (fun u => Board.ascent (t u) (d u) (i u)) :=
  (j.cmp (m.add (Num.div (b.sub m) (Num.lit _ 2)))).loc
    (.xyz (.const _ 1) (.const _ 2) (m.signed.sub j.signed))
    (.xyz (.const _ 2) (.const _ 2) (j.signed.sub b.signed))

theorem Num.under (a : Num x h) (m : Num x t) (b : Num x d) (j : Num x i) :
    Location x (fun u => Board.under (h u) (t u) (d u) (i u)) :=
  (j.lt a).loc (a.descent j) ((j.cmp m).loc (Num.ground (m.sub a) (m.sub j)) (m.ascent b j))

namespace BoardTime
variable (p : BoardTime x s)
include p

theorem splice (m : Num x k) (j : Num x i)
    (a : Location x (fun u => f u (i u)))
    (b : Location x (fun u => g u (i u - (s u).time (k u)))) :
    Location x (fun u => (s u).splice (k u) (f u) (g u) (i u)) :=
  (j.cmp (p.time id (Writes.input _) m)).loc a (b.move m)

theorem finish (rev : Bool) (j : Num x i) (a : Location x (fun u => f u (i u))) :
    Location x (fun u => (s u).finish (f u) rev (i u)) := by
  have b : BoardTime x (fun u => (s u).tail 2) := p.part (Num.lit _ 2) p.width
  have l : Num x (fun u => i u - (s u).time 2) :=
    j.sub (p.time id (Writes.input _) (Num.lit _ 2))
  refine p.splice (f := f) (k := fun _ => 2)
    (g := fun u => if rev then (s u).tail 2 |>.reversePlain else (s u).tail 2 |>.plain)
    (Num.lit _ 2) j a ?_
  cases rev
  · exact b.plain l
  exact b.reversePlain l

theorem subway (rev : Bool) (m : Num x t) (j : Num x i) :
    Location x (fun u => (s u).subway (t u) rev (i u)) := by
  have a : Num x (fun u => (s u).time 1) := p.time id (Writes.input _) (Num.lit _ 1)
  have z : Num x (fun u => (s u).time 2) := p.time id (Writes.input _) (Num.lit _ 2)
  exact p.finish (f := fun u => Board.under ((s u).time 1) ((s u).time 1+t u)
    ((s u).time 2)) rev j (a.under (a.add m) z j)

end BoardTime
end CubicHP.Ratio.Cost
