module

public import SquareHP.BeforeDescent

/-! The departure plus the final return is a bounded even prefix
    of the first movement in the last outer pair. -/
@[expose] public section
namespace SquareHP.Rails.Instance.Assignment
open Draw
variable {A : Instance} (P : A.Assignment) {r : ℕ} {p : Site}

theorem prefix_room (h : r ≤ 4) (a : P.finalPrefix r p) :
    0 < p.1 ∧ p.1 ≤ A.gateR ∧ 73*A.s.unitZ < p.2 ∧ p.2 < 100*A.s.unitZ ∧
    (p.1 = A.gateR → p = eastPort A.gateR A.lastY r) := by
  have z := A.levels_room
  have f := A.last_object
  have w : 2 < A.turnL := by unfold turnL; omega
  have g := A.turn_gap
  rcases a with a|a
  · have t := P.exit_visit f r h p a
    have b := P.open_column f t
    have k := P.pass_bounds (A.visit_bound f) t.1
    exact ⟨by omega,b.2.le,k.1,k.2,fun e => (b.2.ne e).elim⟩
  obtain ⟨q,u,e,_⟩ := P.last_road_room h a
  refine ⟨?_,u,P.above_train_axis f q,?_,e⟩
  · rcases q with l|l|l
    · omega
    · omega
    exact (l.1.not_ge u).elim
  rcases q with l|l|l
  · exact l.2.2.2.trans_lt A.last_height.2.1
  · obtain ⟨_,t,d,_⟩ := l.2.2
    exact (P.pass_bounds t d).2
  exact (l.1.not_ge u).elim

private theorem turn_bound {a b c y z Z K : ℤ}
    (l : 600*Z < a) (g : a < b) (v : c = 400*Z)
    (lo : 99*Z < y) (u : z+2 < 100*Z)
    (e : y%2 = 0) (f : z%2 = 0) (p : a%2 = 0) (q : b%2 = 0)
    (t : b-600*Z ≤ 1000*K) (k : Z ≤ K) (h : r ≤ 4) :
    returnCost a b c y z r%2 = 0 ∧ (returnCost a b c y z r:ℤ) ≤ 2500*K := by
  unfold returnCost leftCost
  omega

theorem final_small : A.Small P.finalCost 4000 := by
  intro r h
  have m := A.last_object
  have e := (P.visit_even m).outside r
  have b := ((P.visit_budget m).outside (P.visit_valid m) h).2.2
  have a : P.colL A.lastObj%2 = 0 := (P.visit_even m).1
  have q := home_range m
  have g := A.last_height
  have k := turn_bound (Z := A.s.unitZ) P.last_span.1 P.last_span.2 rfl
    q.1 g.2.1 q.2.2 g.2.2 a A.gates.2.2 A.gate_width A.length_floor h
  have t : P.lastCost r%2 = 0 ∧ (P.lastCost r:ℤ) ≤ 2500*A.lengthUnit := k
  unfold finalCost
  omega

end SquareHP.Rails.Instance.Assignment
