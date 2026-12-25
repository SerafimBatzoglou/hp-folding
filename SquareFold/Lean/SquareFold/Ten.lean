module

public import SquareFold.Refinement
public import SquareFold.Projected10
public import SquareFold.Thresholds

/-! Resolve the last balanced orbit at ten by two short-length queries.
The score stays at nine through eleven. -/
@[expose] public section
namespace SquareFold.Circle
namespace Orbit.Projected10
open Partial

def firstShort : Plan 20 :=
  ⟨4,1,⟨.right,6,0,6,0⟩,[⟨.swap,7,17,7,17⟩,⟨.link,9,16,9,16⟩,⟨.link,10,15,10,15⟩,
    ⟨.link,11,14,11,14⟩,⟨.link,12,13,12,13⟩]⟩

def secondShort : Plan 20 :=
  ⟨4,2,⟨.right,6,1,6,1⟩,[⟨.swap,7,17,7,17⟩,⟨.link,9,16,9,16⟩,⟨.link,10,15,10,15⟩,
    ⟨.link,11,14,11,14⟩,⟨.link,12,13,12,13⟩]⟩

def bothLong : Plan 20 :=
  ⟨0,16,⟨.right,1,15,1,15⟩,[⟨.high,2,13,2,13⟩,⟨.swap,4,12,4,12⟩,⟨.link,6,11,6,11⟩,
    ⟨.link,8,10,8,10⟩]⟩

def lastTree : Refine 20 :=
  (.odd 3
    (.odd 4
    (.odd 5
    (.odd 6
    (.odd 7
    (.odd 8
    (.odd 12
    (.simple ⟨0,16,⟨.link,1,15⟩,[⟨.link,2,14⟩,⟨.slide,3,13⟩,⟨.swap,4,12⟩,⟨.link,6,11⟩,⟨.slide,8,10⟩]⟩)
    (.odd 19
    (.simple ⟨16,12,⟨.link,17,11⟩,[⟨.link,18,10⟩,⟨.slide,19,9⟩,⟨.swap,0,8⟩,⟨.link,1,6⟩,⟨.slide,2,4⟩]⟩)
    (.even 0 (.rich firstShort) (.even 1 (.rich secondShort) (.rich bothLong)))))
    (.simple ⟨15,12,⟨.link,16,11⟩,[⟨.link,17,10⟩,⟨.link,18,9⟩,⟨.swap,0,8⟩,⟨.link,1,6⟩,⟨.link,2,4⟩]⟩))
    (.simple ⟨11,8,⟨.swap,13,7⟩,[⟨.link,14,5⟩,⟨.link,15,3⟩,⟨.link,16,2⟩,⟨.link,17,1⟩,⟨.link,18,0⟩]⟩))
    (.simple ⟨4,1,⟨.link,6,0⟩,[⟨.swap,7,18⟩,⟨.link,9,17⟩,⟨.link,10,16⟩,⟨.link,11,15⟩,⟨.link,12,14⟩]⟩))
    (.simple ⟨0,17,⟨.link,1,16⟩,[⟨.link,2,15⟩,⟨.link,3,14⟩,⟨.link,5,13⟩,⟨.swap,6,11⟩,⟨.link,8,10⟩]⟩))
    (.simple ⟨4,1,⟨.swap,5,19⟩,[⟨.link,7,18⟩,⟨.link,9,17⟩,⟨.link,10,16⟩,⟨.link,11,15⟩,⟨.link,12,14⟩]⟩))
    (.simple ⟨0,17,⟨.link,1,16⟩,[⟨.link,2,15⟩,⟨.link,3,14⟩,⟨.swap,4,12⟩,⟨.link,6,11⟩,⟨.link,8,10⟩]⟩))

theorem finalRow : Row 20 10 [0,1,2,3,5,7,9,10,11,12] := by
  apply Refine.row lastTree
  decide +kernel

end Orbit.Projected10

namespace Search
open SquareHP Orbit

theorem covered_ten : Covered 10 := Projected10.covered Projected10.finalRow

theorem prefix_ten : Prefix 10 := prefix_nine.more covered_ten

theorem nine {w : Word} (l : 10 ≤ lo w) : 9 ≤ (interval pick w).score := by
  have ord : lo w ≤ hi w := min_le_max
  have h := hit (w := w) (j := 0) covered_ten (by unfold eligible; omega) l (by omega)
  rw [need,ite_eq_right (by omega)] at h
  exact h

theorem through_eleven (w : Word) (small : lo w ≤ 11) (f : Fold w) :
    3*f.score ≤ 8*(smallSearch (interval pick) w).score := by
  by_cases le : lo w ≤ 9
  · exact through_nine w le f
  have b := capacity f
  have h := nine (w := w) (by omega)
  rw [smallSearch,ite_eq_right (by omega)]
  unfold cap at b
  split at b <;> omega

def Tail : Prop := ∀ m, 12 ≤ m → m ≤ 26 →
    rungTarget (m-1) < rungTarget m → Covered m

theorem pending_of_tail (tail : Tail) : Pending := by
  intro m a b jump
  by_cases eq : m = 10
  · subst m
    exact covered_ten
  have := (jumps a b).mp jump
  exact tail _ (by omega) b jump

end Search
end SquareFold.Circle
