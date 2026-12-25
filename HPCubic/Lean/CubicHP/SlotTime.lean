module

public import CubicHP.SlotSums

/-! Read a recipe by finite lookup. The tag and deleted offset tests
saturate only where all entries already have the same answer. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit
open Cost Opt CubicHP.Machine.Stack

variable {U V : Type} {x : U → Bits} {y : V → Bits} {s : U → Stream} {p : U → Slot}
    {ds : U → List Opt.Move} {a : U → Action} {j : U → ℕ}

structure SlotTime (x : U → Bits) (p : U → Slot) : Prop where
  rank : Num x (fun u => (p u).rank)
  owner : Num x (fun u => (p u).owner)
  cost : Num x (fun u => (p u).cost)
  bonus : Num x (fun u => (p u).bonus)

theorem SlotTime.via (h : SlotTime x p) (g : V → U) (r : Writes y (fun v => x (g v))) :
    SlotTime y (fun v => p (g v)) :=
  ⟨h.rank.via g r,h.owner.via g r,h.cost.via g r,h.bonus.via g r⟩

structure ActionTime (x : U → Bits) (a : U → Action) : Prop where
  width : Num x (fun u => (a u).width)
  code : Num x (fun u => (a u).code)
  long : Test x (fun u => (a u).long = true)

theorem width_time (q : PlanInput x ds) (m : Num x j) :
    Num x (fun u => prefixWidth (ds u) (j u)) :=
  Num.sum m (f := fun u i => (record (ds u) i).width) (fun {_} g {_ _} r i => q.widths g r i)

theorem issued_time (b : RowInput x s) (q : PlanInput x ds) (m : Num x j) :
    ActionTime x (fun u => issued (s u) (ds u) (j u)) := by
  have w : Num x (fun u => (record (ds u) (j u)).width) := q.widths id (Writes.input _) m
  exact ⟨w,q.tags id (Writes.input _) m,
    (b.drop (width_time q m)).letter (w.sub (Num.lit _ 1)) (fun z => !(short z))⟩

namespace ActionTime
variable (h : ActionTime x a)
include h

theorem via (g : V → U) (r : Writes y (fun v => x (g v))) :
    ActionTime y (fun v => a (g v)) :=
  ⟨h.width.via g r,h.code.via g r,h.long.via g r⟩

theorem number (f : Recipe → ℕ) : Num x (fun u => f (a u).rule) := by
  apply ((h.code.capped 162).number fun k => f (recipe k.val)).congr
  intro u
  simp only [LocalPlan.cap,cap_recipe,Action.rule]

theorem deleted (m : Num x j) :
    Test x (fun u => j u ∈ (a u).rule.deleted) := by
  have r := (h.code.capped 162).pair (m.capped 5)
  refine ⟨_,r.lookup (fun k => [decide (k.2.val ∈ (recipe k.1.val).deleted)]),?_⟩
  intro u
  simp only [LocalPlan.cap,decide_eq_true_eq,cap_deleted,Action.rule]

theorem credit (m : Num x j) : Num x (fun u => (a u).credit (j u)) := by
  have f := (m.eq (h.number Recipe.anchor)).cond (h.number Recipe.bonus) (Num.lit _ 0)
  have g := (m.eq (h.width.sub (Num.lit _ 1))).cond (h.number (fun r => r.direct.toNat)) (Num.lit _ 0)
  exact f.add g

theorem pad : Test x (fun u => ((a u).rule.padLong && (a u).long) = true) := by
  have f := (h.number (fun r => r.padLong.toNat)).eq (Num.lit _ 1)
  exact (f.and h.long).iff fun _ => by simp

end ActionTime
end CubicHP.Ratio.Frontier.Interval.Edit
