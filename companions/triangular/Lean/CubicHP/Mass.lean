module

public import CubicHP.Patch

/-! The H population of one complete cross. This is independent
    of the order or number of the supply events. -/
@[expose] public section
namespace CubicHP.Build
open Spell Letter

theorem hot_core (l : List ℕ) : (hs (core l)).card = cost l + 3 := by
  have u := h_through l [P,H,H,H]
  rw [through_core,List.append_nil,h_cons] at u
  have k : hCount [P,H,H,H] = 3 := by decide
  rw [k] at u
  exact u

theorem pass_cost (l : List ℕ) : cost (passes l) = 3*cost l + 10 := by
  simp only [passes,cost,List.map_append,List.map_reverse,List.map_cons,List.map_nil,
    List.sum_append,List.sum_reverse,List.sum_cons,List.sum_nil]
  omega

theorem extend_cost (l r : List ℕ) (q : ℕ) :
    cost (l ++ q::r) = cost l + (3+2*q) + cost r := by
  simp only [cost,List.map_append,List.map_cons,List.sum_append,List.sum_cons,Nat.add_assoc]

theorem Program.mass {a d n s : List ℕ} (p : Program a d n s) :
    (cost a + 3) + (cost d + 3) + (cost s + 3) = 5*(cost n + 3) + 4 := by
  induction p with
  | last _ => rw [pass_cost]; omega
  | more _ side _ ih =>
    simp only [extend_cost,pass_cost]
    cases side <;> simp only [stroke,ite_true,reduceCtorEq,ite_false] <;> omega

theorem cross_mass {M w : ℕ} (A B C : Name M w) (pos : 0 < w) :
    weight (data .AB A B) + weight (data .BC B C) + weight (supply A C) =
      5*weight (idle M w) + 4 :=
  (triangle_program A B C pos).mass

end CubicHP.Build
