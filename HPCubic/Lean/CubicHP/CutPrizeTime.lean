module

public import CubicHP.CutSelectTime

/-! Compute the clipped lower bound for every cut and maximize it.
All reads are from the same chronological calendar. -/
@[expose] public section
namespace CubicHP.Ratio
open Slide CubicHP.Machine.Stack
noncomputable section

namespace Cost.WindowTime

variable {U : Type} {x : U → Bits} {w : U → Word} {c : U → Scene}
  (h : WindowTime x c)
include h

theorem missing (o : Bool) : Num x (fun u => (c u).missing o) := by
  apply Num.sum ((Num.lit _ 2).mul h.n) (f := fun u i => (c u).s.dummy ((c u).pin o i))
  intro V g y j r m
  exact h.roll.dummy g r ((h.via g r).pin o m)

theorem bonus (a : Input x w) (o : Bool) : Num x (fun u => (c u).bonus o) := by
  have v := h.scene a
  apply (((v.board o false).charge).add ((v.board o true).charge)).congr
  intro u
  rw [Scene.board_charge,Scene.board_charge,Scene.required_eq,Scene.required_eq,Scene.quota_sum]

theorem value (a : Input x w) : Num x (fun u => (c u).value) := by
  have demand := ((Num.lit _ 6).mul h.n).add ((h.bonus a false).add (h.bonus a true))
  have debit := (Num.lit _ 4).add ((Num.lit _ 3).mul ((h.missing false).add (h.missing true)))
  exact demand.sub debit

end Cost.WindowTime

namespace Frontier.Interval.Edit
open Cost Bands

structure CalendarTime {U : Type} (x : U → Bits) (w : U → Word) (t v : Index) : Prop where
  roll : RollTime x (fun u => clock (w u) t v)
  raw : Access x (fun u => atTime (w u) t v)
  owner : Access x (fun u j => (slot (calendar (w u) t v) j).2.owner)

namespace CalendarTime

variable {U V : Type} {x : U → Bits} {y : V → Bits} {w : U → Word}
    {t v : Index} {i : U → ℕ} (h : CalendarTime x w t v)
include h

theorem via (g : V → U) (r : Writes y (fun z => x (g z))) :
    CalendarTime y (fun z => w (g z)) t v :=
  ⟨h.roll.via g r,fun {_} f {_ _} p j => h.raw (g ∘ f) (Writes.via r f p) j,
    fun {_} f {_ _} p j => h.owner (g ∘ f) (Writes.via r f p) j⟩

theorem window (m : Num x i) :
    WindowTime x (fun u => scene (w u) t v (i u)) :=
  ⟨h.roll,m,fun {_} f {_ _} r j => h.raw f r j,
    fun o => Test.const x ((tableFor t v o).2.2 = true)⟩

theorem bestCut (a : Input x w) : Num x (fun u => Edit.bestCut (w u) t v) := by
  apply Num.winner h.roll.size (f := fun u => prize (w u) t v)
  intro V g z j r m
  have c := (h.via g r).window m
  exact ((Num.lit _ 5).cmp c.len).cond (c.value (a.via g r)) (Num.lit _ 0)

theorem chosen (a : Input x w) : WindowTime x (fun u => Edit.chosen (w u) t v) :=
  h.window (h.bestCut a)

theorem guard (a : Input x w) : Test x (fun u => useCut (w u) t v) :=
  ((Num.lit _ cutoff).cmp a.minorityCount).and ((Num.lit _ 5).cmp (h.chosen a).len)

theorem material (a : Input x w) (o b : Bool) (m : Num x i) :
    Num x (fun u => (Edit.material (w u) t v o b (i u)).owner) := by
  have c := h.chosen a
  exact h.owner id (Writes.input _) (c.pin o (c.along o b m))

theorem seams (a : Input x w) (o b : Bool) :
    Query x (fun u j => splitAt (w u) t v o b j = true) := by
  intro V g y j r m
  have p := h.via g r
  have q := a.via g r
  exact ((p.material q o b (m.sub (Num.lit _ 1))).eq (p.material q o b m)).neg.iff
    fun _ => by simp [splitAt]

end CalendarTime
end Frontier.Interval.Edit
end
end CubicHP.Ratio
