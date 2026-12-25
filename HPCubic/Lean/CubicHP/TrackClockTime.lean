module

public import CubicHP.TrackTime

/-! Turn access to a selected schedule into time and charge queries
in the reading direction of each track. -/
@[expose] public section
namespace CubicHP.Ratio.Cost
open Slide CubicHP.Machine.Stack
noncomputable section

structure SceneTime {U : Type} (x : U → Bits) (c : U → Scene) (w : U → Word) : Prop where
  len : Num x (fun u => (c u).len)
  zero : Num x (fun u => (c u).zero (w u))
  rev : ∀ o, Test x (fun u => (c u).rev o = true)
  mark : ∀ o, Access x (fun u => (c u).mark (w u) o)
  owe : ∀ o b, Access x (fun u => (c u).owe o b)

namespace SceneTime
variable {U V : Type} {x : U → Bits} {y : V → Bits} {w : U → Word}
    {c : U → Scene} {i : U → ℕ} (h : SceneTime x c w)
include h

theorem via (g : V → U) (r : Writes y (fun v => x (g v))) :
    SceneTime y (fun v => c (g v)) (fun v => w (g v)) :=
  ⟨h.len.via g r,h.zero.via g r,fun o => (h.rev o).via g r,
    fun o {_} f {_ _} t j => h.mark o (g ∘ f) (Writes.via r f t) j,
    fun o b {_} f {_ _} t j => h.owe o b (g ∘ f) (Writes.via r f t) j⟩

theorem n : Num x (fun u => (c u).n) :=
  Num.div (h.len.sub (Num.lit _ 3)) (Num.lit _ 2)

theorem base (b : Bool) : Num x (fun u => (c u).base b) := by
  cases b
  · exact Num.lit x 0
  exact h.n

theorem stamp (o : Bool) (m : Num x i) :
    Num x (fun u => (c u).mark (w u) o (i u)) :=
  h.mark o id (Writes.input _) m

theorem finish (o : Bool) : Num x (fun u => (c u).finish (w u) o) :=
  h.stamp o (((Num.lit _ 2).mul h.n).sub (Num.lit _ 1))

theorem startAt (o b : Bool) : Num x (fun u => (c u).startAt (w u) o b) :=
  h.stamp o (h.base b)

theorem endAt (o b : Bool) : Num x (fun u => (c u).endAt (w u) o b) :=
  h.stamp o (((h.base b).add h.n).sub (Num.lit _ 1))

theorem duration (o b : Bool) : Num x (fun u => (c u).duration (w u) o b) :=
  (h.endAt o b).sub (h.startAt o b)

theorem along (o b : Bool) (m : Num x i) :
    Num x (fun u => (c u).along o b (i u)) :=
  (h.base b).add ((h.rev o).cond ((h.n.sub (Num.lit _ 1)).sub m) m)

theorem elapsed (o b : Bool) (m : Num x i) :
    Num x (fun u => (c u).elapsed (w u) o b (i u)) := by
  have f := (h.stamp o (h.along o b m)).sub (h.startAt o b)
  exact (h.rev o).cond ((h.duration o b).sub f) f

theorem bill (o b : Bool) (m : Num x i) : Num x (fun u => (c u).bill o b (i u)) := by
  have k := Num.minimum (h.n.sub (Num.lit _ 4)) (m.sub (Num.lit _ 1))
  exact Num.sum k (f := fun u j => (c u).owe o b (j+1))
    (fun {_} g {_ _} t j => h.owe o b g t j.succ)

theorem board (o b : Bool) : BoardTime x (fun u => (c u).board (w u) o b) :=
  ⟨h.n.sub (Num.lit _ 1),fun {_} g {_ _} t j => (h.via g t).elapsed o b j,
    fun {_} g {_ _} t j => (h.via g t).bill o b j⟩

end SceneTime
end
end CubicHP.Ratio.Cost
