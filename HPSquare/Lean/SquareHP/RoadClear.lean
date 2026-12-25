module

public import SquareHP.RoadVisit

/-! Exclude the low exit, the outer climb and the initial sweep
    separately from the regions used by later connecting movements. -/
@[expose] public section
namespace SquareHP.Rails.Instance.Assignment
open Draw
variable {A : Instance} (P : A.Assignment) {i r : ℕ} {p : Site} {U L R : Regions} {n : Costs}

theorem above_train_axis (m : i ∈ A.objects) (b : P.shuttleZone i p) :
    73*A.s.unitZ < p.2 := by
  have h := home_range m
  have q := (A.pass_pair m).2.2.2.1
  have := A.levels_room
  rcases b with l|l|l
  · have := l.2.2.1
    omega
  · obtain ⟨t,w,k,_⟩ := l.2.2
    exact (P.pass_bounds w k).1
  have := l.2.2.1
  omega

theorem first_excludes (m : i ∈ A.objects) (a : P.firstRoad p) (b : P.shuttleZone i p) :
    False := by
  have f := A.first_object
  have q := P.first_gap f
  have k := P.col_order f
  rcases b with l|l|l
  · exact (q.1.trans k).not_ge (a.2.1.trans l.2.1.le)
  · obtain ⟨t,u,v,d,_,e,_⟩ := l.2.2
    have eq := P.same_pass u (A.visit_bound f) v a.1
    have w : i = A.s.m := by
      have h := (A.object_range.mp m).1
      rcases h.eq_or_lt with z|z
      · exact z.symm
      exact ((A.s.visit_order le_rfl z).not_ge (d.trans eq.le)).elim
    subst i
    exact k.not_ge (a.2.1.trans (e eq))
  exact l.1.not_ge a.2.2

theorem road_shuttle (m : i ∈ A.objects) (hr : r ≤ 4) (a : P.fromTrain r p)
    (b : P.shuttleZone i p) : False := by
  rcases a with d|d|d
  · have := low_run d hr
    have := P.above_train_axis m b
    have := A.levels_room
    omega
  · have h := d.1
    rcases b with u|u|u
    · exact A.gates.1.not_ge (h.le.trans u.2.1.le)
    · exact h.not_ge u.2.1
    have := A.away_above i
    have := u.2.2.1
    have := d.2.2.2
    omega
  exact P.first_excludes m d.1 b

theorem road_area (hr : r ≤ 4) (a : P.fromTrain r p) (b : P.topArea p) : False := by
  rcases b with ⟨i,m,v,d,_⟩|⟨i,m,_,w⟩
  · obtain ⟨e,q,_⟩ := P.road_visit m hr a v
    exact (d e).ne q
  exact P.road_shuttle m hr a w

theorem FirstRoute.join_row (f : P.FirstRoute U) (g : P.TopRow P.firstCost n L R) :
    Touch (mergeSites U L) R (P.startPort A.s.m) := by
  apply g.first.prepend
  exact fun _ h _ t p a b => P.road_area h (f.room _ h p a) (g.inside _ t p b)

end SquareHP.Rails.Instance.Assignment
