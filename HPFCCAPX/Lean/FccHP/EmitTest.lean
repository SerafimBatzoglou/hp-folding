module

public import FccHP.ActiveTest

/-! The complete cut-1 classification of all four templates. -/
@[expose] public section
namespace FccHP.Seven
open Alphabet
variable {bits : ℕ} {pos : 0 < bits} {w : Word} {l m r s t o e a b c d i j : ℕ}
  {A B C : ℕ → Idx w} {x y : Idx w} {xs ys : List (Tag (period bits))}
variable {role : Role} {low high : Idx w → Prop}

theorem test_cut (a : Role) (top : s+18 ≤ 108*bits) :
    AtCut pos (s+2) a (testWord pos s a) := by
  cases a <;> rw [testWord]
  · simp only [List.append_assoc]
    apply active_donor (r := s+18) (by omega)
    refine Decodes.append (m := s+9) (decode_single (by omega) (by omega)) ?_
    refine Decodes.append (m := s+12) (decode_excursion (by omega) (by omega)) ?_
    exact Decodes.append (m := s+15) (decode_excursion (by omega) (by omega))
      (decode_excursion (by omega) top)
  · exact cut_left (l := s) (m := s+12) (r := s+18)
      (decode_excursion (by omega) (by omega)) (decode_excursion (by omega) top)
      (by omega) (by omega) (loop_neutral (by omega) (by omega) (by omega))
  · have p := decode_single (pos := pos) (l := s) (r := s+3) (by omega) (by omega)
    have q := Decodes.append p (decode_excursion (r := s+6) (by omega) (by omega))
    have u := decode_excursion (pos := pos) (l := s+6) (r := s+9) (by omega) (by omega)
    refine cut_left (Decodes.append q u) (decode_single (by omega) top) (by omega) (by omega) ?_
    exact cut_left q u (by omega) (by omega) (active_borrower (by omega) (by omega) (by omega))
  · exact single_neutral (by decide) (by omega) (by omega) top

end FccHP.Seven
