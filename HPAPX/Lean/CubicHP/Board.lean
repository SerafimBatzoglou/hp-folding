module

public import CubicHP.Event

/-! A whole stack splits into the first interval, a width-two gate
    and the remaining stack. This includes empty lists of gates. -/
@[expose] public section
namespace CubicHP.Build
open Spell

theorem finish_join (x : ℤ) (l n : List ℕ) :
    finish x (l ++ 2::n) = finish (finish x l + 14) n := by
  simp only [finish,span,List.map_append,List.map_cons,List.sum_append,List.sum_cons]
  omega

theorem bar_split (x : ℤ) (l n : List ℕ) (a : Rail) :
    bar x a (core (l ++ 2::n)) = bar x a (core l) ++ straight (finish x l) a 2 ++
      bar (finish x l + 14) a (core n) := by
  rw [core_join,bar_append,bar_append,straight,List.length_append,core_length,gap_length]
  rw [show x + ↑(span l + 3) = finish x l + 1 by unfold finish; omega,
    show x + ↑(span l + 3 + (3+5*2)) = finish x l + 14 by unfold finish; omega]

theorem Crew.board_split (r : Crew) (b : Rail) (x : ℤ) (l n : List ℕ) :
    r.board b x (l ++ 2::n) = r.board b x l +
      r.fleet b (fun a => straight (finish x l) a 2) + r.board b (finish x l+14) n := by
  simp only [board,fleet_eq,bar_split,bag_append]
  ac_rfl

end CubicHP.Build
