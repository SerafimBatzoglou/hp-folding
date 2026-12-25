module

public import CubicHP.LocalRegion

/-! A template needs only origin-based coordinates. Compile both
orientations, ordinary alternatives, relative timestamps and links. -/
@[expose] public section
namespace CubicHP.Ratio
open Arm Weave LocalPlan
noncomputable section

namespace LocalPlan.Timing

def orientDrawing (c : Timing) (b : Bool) (f : Drawing) (i : ℕ) : Line :=
  fun j => place c.count b i (f i j)

def Fits (c : Timing) (ys : Tags) (f : Drawing) :=
  ∀ i, i+1 < c.count → i ≠ top c.count → Request c i (c.kept ys i) →
    Template (down c.count i) (moved c.count c.tags ys i) (c.kept ys i).two
      (c.gap i) (c.observed i) (c.payment ys i) (f i)

theorem Request.active {c : Timing} {i : ℕ} {tag : Tag} (a : c.Request i tag) :
    tag.active := by cases a <;> rfl

theorem Good.orient {c : Timing} {z : ℕ} {f : Drawing} {ys : Tags}
    (g : c.Good z) (b : Bool) (h : c.Fits ys f) : c.Draws b ys (c.orientDrawing b f) := by
  intro i u v a
  have q := h i u v a
  refine ⟨Leg.of_local u v q.toRun q.first q.last ?_,q.wins.place _ _ _⟩
  intro j l
  rcases q.inside j l with d|d
  · exact .inl (d.inside u v)
  exact .inr (Outside.inside g.safe.clipped u v a.active d)

end LocalPlan.Timing

namespace Cost
open CubicHP.Machine.Stack

/-- Remaining time obligations on the schedules, separate from the
specialized interval evaluators. -/
structure ScheduleTime (c : Word → Timing) (ys : Word → Tags) : Prop where
  size : Num letters (fun w => (c w).count)
  clock : ∀ {U : Type} {x : U → Bits} {s : U → Word} {i : U → ℕ},
    Input x s → Num x i → Num x (fun u => (c (s u)).clock (i u))
  active : Query letters (fun w i => ((c w).kept (ys w) i).active)

def DrawTime (f : Word → Drawing) :=
  ∀ {U : Type} {x : U → Bits} {s : U → Word} {i j : U → ℕ},
    Input x s → Num x i → Num x j → Location x (fun u => f (s u) (i u) (j u))

variable {c : Word → Timing} {ys : Word → Tags} {f g : Word → Drawing}

theorem ScheduleTime.rail (h : ScheduleTime c ys) (b : Bool) (r : DrawTime f) :
    RailTime (fun w => (c w).rail ((c w).use b (ys w) ((c w).orientDrawing b (f w)))) := by
  constructor
  · intro U x s i q k
    exact (h.clock q k).sub (h.clock q (.lit _ 0))
  intro U x s i j q k l
  have m := h.size.via s q
  have gap : Num x (fun u => (c (s u)).gap (i u)) := (h.clock q k.succ).sub (h.clock q k)
  have z := (h.active s q k).loc (Location.place m b k (r q k l)) (m.ordinary b k gap l)
  apply z.congr
  intro u
  simp only [Timing.rail,Timing.use]
  split <;> rfl

theorem ScheduleTime.start (h : ScheduleTime c ys) :
    Num letters (fun w => (c w).clock 0) :=
  h.clock (s := id) (Writes.input _) (.lit _ 0)

theorem ScheduleTime.last (h : ScheduleTime c ys) :
    Num letters (fun w => (c w).last) :=
  h.clock (s := id) (Writes.input _) (h.size.sub (Num.lit _ 1))

theorem timed_assembly (a : ScheduleTime frontTimes back) (b : ScheduleTime backTimes front)
    (u : DrawTime f) (v : DrawTime g) :
    BeltTime (fun w => assemble w ((frontTimes w).orientDrawing false (f w))
      ((backTimes w).orientDrawing true (g w))) := by
  have p : Input letters id := Writes.input _
  exact ⟨a.size,((Num.lit _ 2).mul p.period).sub (a.last.add b.last),
    (a.start.add b.start).sub p.period,a.rail false u,b.rail true v⟩

end Cost

def MixedTiming : Prop :=
  Cost.ScheduleTime frontTimes back ∧ Cost.ScheduleTime backTimes front

def Templates : Prop :=
  ∃ f g : Word → Drawing, Cost.DrawTime f ∧ Cost.DrawTime g ∧
    ∀ w, cutoff ≤ minority w →
      (frontTimes w).Fits (back w) (f w) ∧ (backTimes w).Fits (front w) (g w)

theorem Templates.programs (time : MixedTiming) (proof : Templates) : BranchPrograms := by
  obtain ⟨f,g,u,v,q⟩ := proof
  refine ⟨fun w => (frontTimes w).orientDrawing false (f w),
    fun w => (backTimes w).orientDrawing true (g w),
    Cost.timed_assembly time.1 time.2 u v,time.1.start,?_⟩
  intro w h
  exact ⟨(front_good h).orient false (q w h).1,(back_good h).orient true (q w h).2⟩

theorem templates_suffice (time : MixedTiming) (mixed : Templates) (circular : CircularWalk) :
    Target := branches_suffice (mixed.programs time) circular

end
end CubicHP.Ratio
