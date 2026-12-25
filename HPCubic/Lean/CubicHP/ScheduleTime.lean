module

public import CubicHP.ShiftTime

/-! Compile the full schedules, including absolute timestamps and the
active flags after the simultaneous, opposite-arm displacement. -/
@[expose] public section
namespace CubicHP.Ratio
open Arm LocalPlan
noncomputable section
open scoped Classical

namespace Cost
open CubicHP.Machine.Stack

structure Profile {U : Type} (x : U → Bits) (c : U → Timing) : Prop where
  limit : Num x (fun v => (c v).limit)
  blocks : Num x (fun v => (c v).blocks)
  primary : Query x (fun v => (c v).primary)
  times : Access x (fun v => (c v).time)
  raw : RawTime x (fun v => (c v).raw) (fun v => (c v).widths)

namespace Profile

variable {U V : Type} {x : U → Bits} {y : V → Bits} {c : U → Timing}
  {i j : U → ℕ} {ys : U → Tags}

theorem via (q : Profile x c) (g : V → U) (src : Writes y (fun v => x (g v))) :
    Profile y (fun v => c (g v)) :=
  ⟨q.limit.via g src,q.blocks.via g src,
    Query.via (p := fun v => (c v).primary) q.primary g src,
    Access.via (s := fun v => (c v).time) q.times g src,q.raw.via g src⟩

theorem time (q : Profile x c) (k : Num x i) :
    Num x (fun v => (c v).time (i v)) := q.times id (Writes.input _) k

theorem count (q : Profile x c) : Num x (fun v => (c v).count) :=
  (Num.lit _ 8).mul q.blocks

theorem tags (q : Profile x c) : TagsTime x (fun v => (c v).tags) :=
  q.raw.tags.clip q.blocks

theorem source (q : Profile x c) (k : Num x i) :
    Num x (fun v => (c v).source (i v)) := q.raw.tags.old q.blocks k

theorem advance (q : Profile x c) (k : Num x i) :
    Num x (fun v => (c v).advance (i v)) := by
  have middle : Num x (fun v => 4*(c v).blocks) := (Num.lit _ 4).mul q.blocks
  have turn := q.raw.tags.lock (q.raw.tags.src q.blocks q.blocks)
  have test : Test x (fun v => (c v).change (i v)) :=
    turn.and ((middle.cmp k).and (k.cmp (middle.add (Num.lit _ 2))))
  exact test.cond (Num.lit _ 3) (Num.lit _ 0)

theorem index (q : Profile x c) (k : Num x i) :
    Num x (fun v => (c v).index (i v)) :=
  (q.raw.ordinal (q.source k)).add (q.advance k)

theorem primaryAt (q : Profile x c) (k : Num x i) :
    Num x (fun v => LocalPlan.primaryAt (c v).primary (c v).limit (i v)) :=
  q.limit.locate k (p := fun v => (c v).primary) q.primary

theorem site (q : Profile x c) (k : Num x i) :
    Num x (fun v => (c v).site (i v)) := q.primaryAt (q.index k)

theorem dummyTime (q : Profile x c) : Num x (fun v => (c v).dummyTime) := by
  have last := q.limit.sub (Num.lit _ 1)
  have test : Test x (fun v => (c v).primary ((c v).limit-1)) :=
    q.primary id (Writes.input _) last
  exact (q.time last).sub (test.cond (Num.lit _ 0) (Num.lit _ 1))

theorem clock (q : Profile x c) (k : Num x i) :
    Num x (fun v => (c v).clock (i v)) :=
  ((q.source k).lt q.raw.tags.len).cond (q.time (q.site k)) q.dummyTime

theorem gap (q : Profile x c) (k : Num x i) : Num x (fun v => (c v).gap (i v)) :=
  (q.clock k.succ).sub (q.clock k)

theorem shrink (q : Profile x c) (k : Num x i) : Num x (fun v => (c v).shrink (i v)) :=
  ((q.source k.succ).lt q.raw.tags.len).cond (Num.lit _ 0) (Num.lit _ 1)

theorem height (q : Profile x c) (k : Num x i) (m : Num x j) :
    Num x (fun v => (c v).height (i v) (j v)) :=
  (m.sub (q.advance k)).sub (q.shrink k)

theorem kept (q : Profile x c) (a : TagsTime x ys) (k : Num x i) :
    TagTime x (fun v => (c v).kept (ys v) (i v)) :=
  q.tags.keep a q.count k

theorem payment (q : Profile x c) (a : TagsTime x ys) (k : Num x i) :
    Num x (fun v => (c v).payment (ys v) (i v)) := by
  have p := q.kept a k
  have h := q.height k (p.code.div (Num.lit _ 5))
  apply (p.two.cond ((Num.lit _ 3).mul h) p.credit).congr
  intro v
  unfold Timing.payment
  cases (c v).kept (ys v) (i v) with
  | quiet => rfl
  | single => rfl
  | double h b =>
    have e : (Tag.double h b).code / 5 = h := by cases b <;> simp [Tag.code] <;> omega
    rw [e]; rfl

theorem schedule {d : Word → Timing} {z : Word → Tags}
    (q : Profile letters d) (a : TagsTime letters z) : ScheduleTime d z := by
  refine ⟨q.count,?_,?_⟩
  · intro W y s j src k
    exact (q.via s src).clock k
  · intro W g y j src k
    exact ((q.via g src).kept (a.via g src) k).active

end Profile

theorem frontProfile : Profile letters frontTimes := by
  have a : Input letters id := Writes.input _
  exact ⟨scans.cut,timeGroups,a.primary,a.front,rawFront⟩

theorem backProfile : Profile letters backTimes := by
  have a : Input letters id := Writes.input _
  exact ⟨scans.other,timeGroups,a.opposite,a.back,rawBack⟩

end Cost

theorem mixed_timing : MixedTiming :=
  ⟨Cost.frontProfile.schedule Cost.backProfile.tags,
    Cost.backProfile.schedule Cost.frontProfile.tags⟩

theorem geometry_suffices (mixed : Templates) (circular : CircularWalk) : Target :=
  templates_suffice mixed_timing mixed circular

end
end CubicHP.Ratio
