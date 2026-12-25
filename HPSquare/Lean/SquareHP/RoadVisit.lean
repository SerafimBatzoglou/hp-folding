module

public import SquareHP.RoadCost

/-! The climb reaches the visit regions only at one designated
    boundary. Its low part meets the train only at the exit ports. -/
@[expose] public section
namespace SquareHP.Rails.Instance.Assignment
open Draw
variable {A : Instance} (P : A.Assignment) {i r : ℕ} {p : Site} {U L R : Regions} {n : Costs}

theorem low_run (a : eastLine A.trainE A.gateR A.s.frameY r p) (h : r ≤ 4) :
    p.2 < 46*A.s.unitZ := by
  have := A.levels_room
  unfold eastLine horiz at a
  omega

theorem road_visit (m : i ∈ A.objects) (h : r ≤ 4) (b : P.fromTrain r p)
    (v : P.atVisit i p) :
    i = A.s.m ∧ p.1 = P.colR i ∧ p = westPort (P.colR i) (A.homeY i) r := by
  rcases b with a|a|⟨⟨a,l,_⟩,u⟩
  · have := low_run a h
    have := P.pass_bounds (A.visit_bound m) v.1
    omega
  · exact ((P.open_column m v).2.not_ge a.1.le).elim
  have e := P.meet_visit m A.first_object v.1 a
  subst i
  have q := le_antisymm v.2.2 l
  exact ⟨rfl,q,u q⟩

theorem FirstRoute.touch_train (f : P.FirstRoute U) :
    Touch A.trainSites U (eastPort A.trainE A.s.frameY) := by
  apply Touch.symm
  intro r i s j p u v
  rcases f.room _ i p u with a|a|a
  · obtain ⟨w,d⟩ := A.train_axial i j v true a.2.1 a.1
    exact ⟨w,d.trans (A.train_ports r).2⟩
  · have l := a.1
    have := (A.train_room j v).2.1
    have z := A.levels_room
    unfold gateR at l
    omega
  exact (P.pass_train (A.visit_bound A.first_object) a.1.1 j v).elim

theorem FirstRoute.touch_descent (f : P.FirstRoute U) (g : P.TopRow P.firstCost n L R) :
    Touch U L (westPort (P.colR A.s.m) (A.homeY A.s.m)) := by
  apply g.enter.first_touch
  intro r i s j p u v
  exact (P.road_visit A.first_object i (f.room _ i p u) (g.room _ j p v).1).2.2

theorem FirstRoute.apart_exit (f : P.FirstRoute U) (m : i ∈ A.objects) :
    Apart U (P.exitSites i) := by
  intro r h s k p u v
  have a := P.road_visit m h (f.room _ h p u) (P.exit_visit m s k p v)
  have b := (P.visit_valid m).out_clear k v
  have w : p.1 ≤ P.portW i := b.2.1
  have e := (P.port_order i).trans (P.port_inside m).2
  have := A.s.slack_gap
  have q := a.2.1
  unfold colR at q
  unfold visitR at e
  omega

end SquareHP.Rails.Instance.Assignment
