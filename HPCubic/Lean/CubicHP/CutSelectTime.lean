module

public import CubicHP.TrackCircuitTime

/-! Access the marker selected by rank in a rotated, filtered window.
The time proof evaluates the total formulas even on out-of-range queries. -/
@[expose] public section
namespace CubicHP.Ratio.Cost
open Slide CubicHP.Machine.Stack
noncomputable section

structure RollTime {U : Type} (x : U → Bits) (s : U → Roll) : Prop where
  size : Num x (fun u => (s u).size)
  q : Num x (fun u => (s u).q)
  color : ∀ o, Query x (fun u j => (s u).color j = o)
  dummy : Access x (fun u => (s u).dummy)
  bonus : Access x (fun u => (s u).bonus)

structure WindowTime {U : Type} (x : U → Bits) (c : U → Scene) : Prop where
  roll : RollTime x (fun u => (c u).s)
  cut : Num x (fun u => (c u).cut)
  raw : Access x (fun u => (c u).raw)
  rev : ∀ o, Test x (fun u => (c u).rev o = true)

variable {U V : Type} {x : U → Bits} {y : V → Bits} {w : U → Word}
    {c : U → Scene} {s : U → Roll} {i : U → ℕ}

theorem RollTime.via (h : RollTime x s) (g : V → U) (r : Writes y (fun v => x (g v))) :
    RollTime y (fun v => s (g v)) :=
  ⟨h.size.via g r,h.q.via g r,
    fun o {_} f {_ _} t j => h.color o (g ∘ f) (Writes.via r f t) j,
    fun {_} f {_ _} t j => h.dummy (g ∘ f) (Writes.via r f t) j,
    fun {_} f {_ _} t j => h.bonus (g ∘ f) (Writes.via r f t) j⟩

namespace WindowTime
variable (h : WindowTime x c)
include h

theorem via (g : V → U) (r : Writes y (fun v => x (g v))) :
    WindowTime y (fun v => c (g v)) :=
  ⟨h.roll.via g r,h.cut.via g r,fun {_} f {_ _} t j =>
    h.raw (g ∘ f) (Writes.via r f t) j,fun o => (h.rev o).via g r⟩

theorem len : Num x (fun u => (c u).len) := by
  refine (Num.tallyOf h.roll.size (p := fun u j => (c u).s.color j = false ∧
    dist (c u).s.size (c u).cut j < (c u).s.q) ?_).congr ?_
  case refine_2 =>
    intro u
    simp [Schedule.len,Roll.length,Roll.side,selected,tally]
    apply congrArg Finset.card
    ext j
    simp
  intro W g z j r m
  have a := h.via g r
  have d := (a.cut.cmp m).cond (m.sub a.cut) ((a.roll.size.sub a.cut).add m)
  exact (h.roll.color false g r m).and (Num.lt d a.roll.q)

theorem n : Num x (fun u => (c u).n) :=
  Num.div (h.len.sub (Num.lit _ 3)) (Num.lit _ 2)

theorem rotate (m : Num x i) :
    Num x (fun u => Slide.rotate (c u).s.size (c u).cut (i u)) := by
  have v := h.cut.add m
  exact (Num.lt v h.roll.size).cond v (v.sub h.roll.size)

theorem select (o : Bool) (m : Num x i) : Num x (fun u => (c u).select o (i u)) := by
  apply Num.locate h.roll.size m (p := fun u => (c u).eligible o)
  intro W g z j r k
  have a := h.via g r
  have col := h.roll.color o g r (a.rotate k)
  cases o
  · exact col.and (k.lt a.roll.q)
  exact col.and (a.roll.q.cmp k)

theorem offset (m : Num x i) : Num x (fun u => (c u).offset (i u)) :=
  (m.lt h.n).cond m ((h.len.sub ((Num.lit _ 2).mul h.n)).add m)

theorem pin (o : Bool) (m : Num x i) : Num x (fun u => (c u).pin o (i u)) :=
  h.rotate (h.select o (h.offset m))

theorem absolute (a : Input x w) (o : Bool) (m : Num x i) :
    Num x (fun u => (c u).absolute (w u) o (i u)) := by
  have pos := h.select o (h.offset m)
  have raw := h.raw id (Writes.input _) (h.rotate pos)
  exact raw.add ((Num.lt (h.cut.add pos) h.roll.size).cond (Num.lit _ 0) a.period)

theorem along (o b : Bool) (m : Num x i) : Num x (fun u => (c u).along o b (i u)) := by
  have base : Num x (fun u => (c u).base b) := by
    cases b
    · exact Num.lit x 0
    exact h.n
  exact base.add ((h.rev o).cond ((h.n.sub (Num.lit _ 1)).sub m) m)

theorem scene (a : Input x w) : SceneTime x c w := by
  have k := h.absolute a false (Num.lit _ 0)
  refine ⟨h.len,k,h.rev,?_,?_⟩
  · intro o W g z j r m
    exact ((h.via g r).absolute (a.via g r) o m).sub (k.via g r)
  intro o b W g z j r m
  have v := h.via g r
  exact h.roll.bonus g r (v.pin o (v.along o b m))

end WindowTime
end
end CubicHP.Ratio.Cost
