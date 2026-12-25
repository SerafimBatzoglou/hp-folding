module

public import SquareHP.LastTurn

/-! After the last visit there is no dip. Place the two straight
    runs in the existing pass regions and the turn in the zone for
    a shuttle with no destination. -/
@[expose] public section
namespace SquareHP.Rails.Instance
open Draw
variable (A : Instance)

def lastY := A.awayY A.lastObj

theorem last_height :
    A.homeY A.lastObj+10 < A.lastY ∧ A.lastY+2 < 100*A.s.unitZ ∧ A.lastY%2 = 0 := by
  have q := A.pass_pair A.last_object
  have t := A.s.pass_position q.1
  have := A.s.slack_gap
  exact ⟨q.2.2.2.1,by unfold lastY awayY; omega,(A.s.even_levels _).2⟩

theorem no_more {i : ℕ} (m : i ∈ A.objects) : A.s.visitAt i ≤ A.s.visitAt A.lastObj := by
  have := (A.object_range.mp m).2
  unfold Size.visitAt
  omega

namespace Assignment
variable {A} (P : A.Assignment) {p : Site} {r : ℕ}

def lastRoad := lastTurn (P.colL A.lastObj) A.gateR A.turnL (A.homeY A.lastObj) A.lastY
def lastCost := returnCost (P.colL A.lastObj) A.gateR A.turnL (A.homeY A.lastObj) A.lastY

theorem last_span :
    A.gateL < P.colL A.lastObj ∧ P.colL A.lastObj < A.gateR := by
  have a := P.first_gap A.last_object
  exact ⟨a.1,(P.col_order A.last_object).trans a.2⟩

theorem last_road : Bundle (westPort (P.colL A.lastObj) (A.homeY A.lastObj))
    (eastPort A.gateR A.lastY) P.lastCost P.lastRoad :=
  last_turn (A.turn_gap.1.trans P.last_span.1) A.last_height.1 P.last_span.2

theorem last_region {t : ℕ} (h : A.s.visitAt A.lastObj ≤ t)
    (lo : A.s.passY t-2 ≤ p.2) (hi : p.2 ≤ A.s.passY t+2) : P.PassRegion t p := by
  have := A.s.big
  have := A.s.slack_lower
  exact P.high_run (by omega) (by omega)
    (fun _ m k => ((A.no_more m).not_gt (h.trans_lt k)).elim)

theorem last_road_room (i : r ≤ 4) (v : P.lastRoad r p) :
    P.shuttleZone A.lastObj p ∧ p.1 ≤ A.gateR ∧
    (p.1 = A.gateR → p = eastPort A.gateR A.lastY r) ∧
    (P.atVisit A.lastObj p → p = westPort (P.colL A.lastObj) (A.homeY A.lastObj) r) := by
  have l := P.last_span
  have f := A.last_object
  rcases last_turn_room A.turn_gap.1 l.1 A.last_height.1 l.2 i v with a|a|a
  · refine ⟨.inl a,by omega,by intro; omega,?_⟩
    intro u
    exact ((P.open_column f u).1.not_ge a.2.1.le).elim
  · have w : P.PassRegion (A.s.visitAt A.lastObj) p := by
      unfold horiz Instance.homeY at a
      exact P.last_region le_rfl (by omega) (by omega)
    refine ⟨.inr (.inl ⟨a.2.1,a.2.2.trans l.2.le,P.road_start f w a.2.2⟩),
      a.2.2.trans l.2.le,fun e => (l.2.not_ge (e.ge.trans a.2.2)).elim,?_⟩
    exact fun u => Prod.ext (le_antisymm a.2.2 u.2.1) a.1
  have k : A.s.visitAt A.lastObj < A.away A.lastObj := Nat.lt_succ_self _
  have w : P.PassRegion (A.away A.lastObj) p := by
    unfold horiz Instance.lastY Instance.awayY at a
    exact P.last_region k.le (by omega) (by omega)
  exact ⟨.inr (.inl ⟨a.2.1,a.2.2,P.road_middle f w⟩),a.2.2,fun e => Prod.ext e a.1,
    fun u => (P.pass_separate (A.visit_bound f) k u.1 w).elim⟩

end Assignment
end SquareHP.Rails.Instance
