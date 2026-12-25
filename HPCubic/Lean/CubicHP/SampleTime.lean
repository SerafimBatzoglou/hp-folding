module

public import CubicHP.ScheduleTime

/-! Physical tests for choosing a branch. In particular the last gap
in a three-secondary exception is measured in backbone steps. -/
@[expose] public section
namespace CubicHP.Ratio.Cost.Profile
open CubicHP.Machine.Stack Arm LocalPlan
noncomputable section

variable {U : Type} {x : U → Bits} {c : U → Timing} {i j a b : U → ℕ} {ys : U → Tags}

theorem down (q : Profile x c) (k : Num x i) :
    Test x (fun v => Weave.down (c v).count (i v)) :=
  (q.count.top.lt k).iff fun _ => by simp [Weave.down]

theorem moved (q : Profile x c) (u : TagsTime x ys) (k : Num x i) :
    Test x (fun v => Weave.moved (c v).count (c v).tags (ys v) (i v)) :=
  (q.tags.move u q.count k).iff fun _ => by simp [Weave.moved]

theorem observed (q : Profile x c) (k : Num x i) :
    Query x (fun v => (c v).observed (i v)) := by
  intro V g w n src t
  have p := q.via g src
  apply p.limit.any (p := fun v j => (c (g v)).time j = (c (g v)).clock (i (g v))+n v)
  intro W f y j sy h
  exact ((p.via f sy).time h).eq (((q.clock k).via (g ∘ f) (Writes.via src f sy)).add (t.via f sy))

theorem secondary (q : Profile x c) : Query x (fun v => (c v).secondary) :=
  fun {_} g {_ _} src k => (q.primary g src k).neg

theorem before (q : Profile x c) (k : Num x i) :
    Num x (fun v => tally (c v).secondary (i v)) :=
  k.tallyOf (p := fun v => (c v).secondary) q.secondary

theorem early (q : Profile x c) (k : Num x i) :
    Access x (fun v => (c v).earlyTime (i v)) := by
  intro V g w n src t
  have p := q.via g src
  have r := k.via g src
  exact (p.time (p.primaryAt ((p.index r).succ.add t))).sub (p.clock r)

theorem late (q : Profile x c) (k : Num x i) (m : Num x b) :
    Access x (fun v => (c v).lateTime (i v) (b v)) := by
  intro V g w n src t
  have p := q.via g src
  have r := k.via g src
  have l := (p.before (p.site r.succ)).sub ((m.via g src).add (p.shrink r))
  have z := p.limit.locate (l.add t) (p := fun v => (c (g v)).secondary) p.secondary
  exact (p.time z).sub (p.clock r)

theorem pool (q : Profile x c) (k : Num x i) (u : Num x a) (v : Num x b) :
    Test x (fun w => (c w).Pool (i w) (a w) (b w)) := by
  have endAt := (q.index k).add u
  have need := (q.before (q.primaryAt endAt)).add (v.add (q.shrink k))
  have avail := q.before (q.site k.succ)
  apply ((Num.lt k.succ q.count).and ((Num.lt endAt (q.index k.succ)).and
    (Num.cmp need avail))).iff
  exact fun _ => ⟨fun ⟨r,s,t⟩ => ⟨r,s,t⟩,fun h => ⟨h.range,h.enough,h.supply⟩⟩

theorem atP (q : Profile x c) (k : Num x i) (m : Num x j) :
    Num x (fun v => (c v).atP (i v) (j v)) := q.primaryAt ((q.index k).add m)

theorem between (q : Profile x c) (k : Num x i) (m : Num x j) :
    Num x (fun v => (c v).between (i v) (j v)) :=
  ((q.atP k m.succ).sub (q.atP k m)).sub (Num.lit _ 1)

theorem tight (q : Profile x c) (k : Num x i) (m : Num x j) :
    Test x (fun v => (c v).tight (i v) (j v)) := by
  have j := q.atP k m.succ
  exact Num.eq (q.time (j.sub (Num.lit _ 1))).succ (q.time j)

theorem octet (q : Profile x c) (k : Num x i) :
    Test x (fun v => (c v).octet (i v)) := by
  have a := q.between k (Num.lit _ 0)
  have b := q.between k (Num.lit _ 1)
  have d := q.between k (Num.lit _ 2)
  have a6 := (Num.lit _ 6).cmp a
  have b6 := (Num.lit _ 6).cmp b
  have d6 := (Num.lit _ 6).cmp d
  have a3 := (a.eq (Num.lit _ 3)).and
    ((q.tight k (Num.lit _ 0)).neg.and (b6.and d6))
  have d3 := (d.eq (Num.lit _ 3)).and
    ((q.tight k (Num.lit _ 2)).neg.and (a6.and b6))
  exact (((Num.lit _ 7).cmp a).and ((Num.lit _ 7).cmp d)).or
    ((((Num.lit _ 4).cmp a).and (b6.and d6)).or
      ((a6.and (b6.and ((Num.lit _ 4).cmp d))).or (a3.or d3)))

end
end CubicHP.Ratio.Cost.Profile
