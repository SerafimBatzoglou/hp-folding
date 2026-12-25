module

public import SquareHP.LastClear

/-! The last eastward leg is higher than all earlier visits and
    right turns. Carry this strict inequality to the gate itself. -/
@[expose] public section
namespace SquareHP.Rails.Instance
open Draw
variable (A : Instance)

def beforeDescent (p : Site) :=
  0 < p.1 ∧ p.1 ≤ A.turnR+2 ∧ 0 < p.2 ∧ p.2 < 100*A.s.unitZ ∧
    (A.gateR ≤ p.1 → p.2 < A.lastY-2)

theorem before_last {i : ℕ} (m : i ∈ A.objects) : A.homeY i+10 < A.lastY :=
  A.s.pass_rise (Nat.lt_succ_of_le (A.no_more m))

theorem last_high : 99*A.s.unitZ < A.lastY :=
  (home_range A.last_object).1.trans (by have := A.last_height; omega)

namespace Assignment
variable {A} (P : A.Assignment) {r t i : ℕ} {p : Site}

theorem before_pass (a : A.s.isPass t) (b : P.PassRegion t p)
    (l : A.gateL ≤ p.1) (u : p.1 ≤ A.gateR) (k : t ≤ A.s.visitAt A.lastObj) :
    A.beforeDescent p := by
  have z := A.levels_room
  have a₁ : 0 < A.gateL := by unfold gateL; omega
  have a₂ : A.gateR ≤ A.turnR+2 := by have := A.turn_gap.2; omega
  have w := P.pass_bounds a b
  refine ⟨a₁.trans_le l,u.trans a₂,by omega,w.2,fun _ => ?_⟩
  have high : p.2 < A.lastY-A.s.slack :=
    b.upper.trans_lt (A.s.pass_apart (show t < A.away A.lastObj from Nat.lt_succ_of_le k))
  have : 2 ≤ A.s.slack := by have := A.s.big; have := A.s.slack_lower; omega
  exact high.trans_le (sub_le_sub_left this _)

theorem before_visit (m : i ∈ A.objects) (u : P.atVisit i p) : A.beforeDescent p := by
  have g := P.open_column m u
  exact P.before_pass (A.visit_bound m) u.1 g.1.le g.2.le (A.no_more m)

private theorem inside_bounds {x y z b v t : ℤ}
    (l : 0 < x) (r : x ≤ b+2) (a : 0 < y) (d : y ≤ v+2)
    (w : v+10 < t) (u : t+2 < 100*z) :
    0 < x ∧ x ≤ b+2 ∧ 0 < y ∧ y < 100*z ∧ y < t-2 := by omega

theorem before_shuttle (m : i ∈ A.objects) (n : i+1 ∈ A.objects) (u : P.shuttleZone i p) :
    A.beforeDescent p := by
  have y : 0 < p.2 := lt_trans (by have := A.levels_room; omega) (P.above_train_axis m u)
  have x : 0 < A.turnL-2 := by have := A.levels_room; unfold turnL; omega
  have g : A.gateL < A.turnR+2 := A.gates.1.trans (by have := A.turn_gap.2; omega)
  have d : 0 < A.gateR := lt_trans (by unfold gateL; have := A.levels_room; omega) A.gates.1
  have aux (l : 0 < p.1) (r : p.1 ≤ A.turnR+2) (b : p.2 ≤ A.homeY (i+1)+2) :
      A.beforeDescent p := by
    obtain ⟨q,k,h,v,t⟩ := inside_bounds l r y b (A.before_last n) A.last_height.2.1
    exact ⟨q,k,h,v,fun _ => t⟩
  rcases u with b|b|b
  · have r := (A.pass_pair m).2.2.2.2
    exact aux (x.trans_le b.1) (b.2.1.trans g).le
      (b.2.2.2.trans (add_le_add_left (by omega : A.awayY i ≤ A.homeY (i+1)) _))
  · obtain ⟨t,a,v,_,e,_⟩ := b.2.2
    exact P.before_pass a v b.1 b.2.1 (e.trans (A.no_more n))
  exact aux (d.trans b.1) b.2.1 b.2.2.2

theorem before_road (h : r ≤ 4) (a : P.fromTrain r p) : A.beforeDescent p := by
  have := A.before_last A.first_object
  have := A.last_high
  have := A.last_height
  have := A.levels_room
  have := A.train_extent
  have := A.turn_gap
  have q : 0 < A.trainW := by unfold trainW; omega
  rcases a with a|a|a
  · unfold eastLine horiz at a
    unfold beforeDescent
    omega
  · unfold climbSide at a
    unfold beforeDescent
    omega
  have m := A.first_object
  exact P.before_pass (A.visit_bound m) a.1.1
    (((P.first_gap m).1.trans (P.col_order m)).le.trans a.1.2.1) a.1.2.2 (A.no_more m)

theorem before_middle (h : r ≤ 4) (a : P.middleRoom r p) : A.beforeDescent p := by
  rcases a with a|a|a|a
  · have := A.train_room h a
    have := A.levels_room
    have := A.end_scale
    unfold beforeDescent turnR gateR
    omega
  · exact P.before_road h a
  · exact P.before_visit A.first_object a.1
  rcases a with ⟨i,m,w,_⟩|⟨i,m,n,w⟩
  · exact P.before_visit m w
  exact P.before_shuttle m n w

theorem before_left (h : r ≤ 4) (a : P.leftRoom r p) :
    0 ≤ p.1 ∧ p.1 ≤ A.turnR+2 ∧ 0 < p.2 ∧ p.2 < 100*A.s.unitZ ∧
    (A.gateR ≤ p.1 → p.2 < A.lastY-2) ∧ (p.1 = 0 → p = eastPort 0 A.portY r) := by
  rcases a with a|a
  · have := A.train_extent
    have := A.levels_room
    have := A.turn_gap
    unfold leftZone portY at a
    exact ⟨a.1,by omega,by omega,by omega,by intro; omega,a.2.2.2.2.1⟩
  obtain ⟨l,u,y,z,b⟩ := P.before_middle h a
  exact ⟨l.le,u,y,z,b,fun e => (l.ne e.symm).elim⟩

end Assignment
end SquareHP.Rails.Instance
