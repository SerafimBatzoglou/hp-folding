module

public import SquareHP.LastSweep

/-! Only the leftmost point of the departure from the last visit
    can meet the two final runs. The trace preceding it stays clear. -/
@[expose] public section
namespace SquareHP.Rails.Instance.Assignment
open Draw
variable {A : Instance} (P : A.Assignment) {r s i : ℕ} {p : Site} {S : Regions}

theorem last_road_visit (h : r ≤ 4) (b : P.lastRoad r p) (m : i ∈ A.objects) (a : P.atVisit i p) :
    i = A.lastObj ∧ p.1 = P.colL i := by
  have g := P.open_column m a
  obtain ⟨v,_,_,t⟩ := P.last_road_room h b
  have e : i = A.lastObj := by
    rcases v with v|v|v
    · exact (g.1.not_ge v.2.1.le).elim
    · obtain ⟨u,j,k,l,_⟩ := v.2.2
      have w := P.same_pass j (A.visit_bound m) k a.1
      rcases (A.object_range.mp m).2.eq_or_lt with eq|lt
      · exact eq
      exact ((A.s.visit_order (A.object_range.mp m).1 lt).not_ge (l.trans w.le)).elim
    exact (g.2.not_ge v.1.le).elim
  subst i
  exact ⟨rfl,congrArg Prod.fst (t a)⟩

theorem road_avoids_left (h : r ≤ 4) (b : P.lastRoad r p) (j : s ≤ 4)
    (a : P.leftRoom s p) : False := by
  have v := (P.last_road_room h b).1
  rcases a with a|a|a|a|a
  · have := a.2.2.2.1
    have := P.above_train_axis A.last_object v
    have := A.levels_room
    omega
  · exact P.shuttle_train v j a
  · exact P.road_shuttle A.last_object j a v
  · exact a.2.ne (P.last_road_visit h b A.first_object a.1).2.symm
  rcases a with ⟨i,m,w,_,k⟩|⟨i,m,n,w⟩
  · obtain ⟨e,u⟩ := P.last_road_visit h b m w
    exact (k e).ne u.symm
  exact P.shuttle_separate m A.last_object (A.object_range.mp n).2 w v

def finalPrefix := mergeSites (P.exitSites A.lastObj) P.lastRoad
def finalCost (r : ℕ) := (P.visitBox A.lastObj).outCost+P.lastCost r

theorem prefix_run : Bundle (P.endPort A.lastObj) (eastPort A.gateR A.lastY)
    P.finalCost P.finalPrefix := by
  have v := (P.visit_valid A.last_object).outbound
  apply v.join P.last_road
  apply v.last_touch
  intro r i s j p a b
  exact (P.last_road_room j b).2.2.2 (P.exit_visit A.last_object r i p a)

theorem MobileLeft.prefix (m : P.MobileLeft S) :
    Touch S P.finalPrefix (P.endPort A.lastObj) := by
  apply m.exit.append
  exact fun r h s j p a b => P.road_avoids_left j b h (m.room r h p a)

end SquareHP.Rails.Instance.Assignment
