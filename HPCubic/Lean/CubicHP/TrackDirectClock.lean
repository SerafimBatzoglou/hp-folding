module

public import CubicHP.TrackDirectTags

/-! All eight direct turns reach the first edited pin at marker
two. Their reward differs only through the four optional contacts. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit.Job
open Opt Slide
noncomputable section

structure DirectBack (d : Job) (mid last extra : Bool) : Prop where
  endH : d.localBoard.H (d.elapsed 2+1)
  long : d.elapsed 2+4 ≤ d.localBoard.duration
  start : d.elapsed 2+3 ≤ d.directTime
  bend : d.localBoard.duration ≠ d.elapsed 2+4 →
    d.directTime+3 ≤ d.localBoard.duration ∧ d.directTime%2 = 1
  middle : mid → d.directTime+3 ≤ d.localBoard.duration ∧ d.localBoard.H d.directTime
  late : last → d.localBoard.H (d.localBoard.duration-1)
  more : extra → d.elapsed 2+6 ≤ d.localBoard.duration ∧ d.localBoard.H (d.elapsed 2+2) ∧
    d.localBoard.H (d.localBoard.duration-1)
  price : d.op.rule.gross ≤ 2+(directLeft d.op.code).toNat+mid.toNat+last.toNat+extra.toNat

variable {d : Job} (s : d.Tile) (h : d.Core)
include s h

theorem Tile.direct_three (w : d.op.width = 3) (v : LastThree d.op.code (d.letterAt 2)) :
    d.DirectBack (decide (useSecond d.op.code (d.letterAt 2)))
      (decide (Outgoing (d.letterAt 2))) false := by
  obtain ⟨a,l,j,r⟩ := v
  have x := s.compact
  have b : 2 < d.op.width := by omega
  have z : d.localBoard.duration = d.elapsed 3 := by rw [x.duration h,w]
  have q : d.elapsed 2+4 ≤ d.elapsed 3 := h.long_time b l
  have e := h.elapsed_even b.le
  have := h.elapsed_even (show 3 ≤ d.op.width by omega)
  have m (k : useSecond d.op.code (d.letterAt 2)) :
      d.elapsed 2+3 ≤ d.directTime ∧ d.directTime+3 ≤ d.localBoard.duration ∧
      d.directTime%2 = 1 ∧ d.localBoard.H d.directTime := by
    have u := j k
    have y : d.letterAt 2 ∈ [3,5,13,15,17,18] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at u
      rcases u with u|u|u <;> rw [u] <;> decide
    have f := (x.second_hit h b y).1
    rw [directTime,ite_eq_left k,z]
    exact ⟨f.enter,f.exit,f.odd,f.letter⟩
  refine ⟨x.next_H h b a,by omega,?_,?_,?_,?_,by simp,r⟩
  · by_cases k : useSecond d.op.code (d.letterAt 2)
    · exact (m k).1
    rw [directTime,ite_eq_right k]
  · intro g
    by_cases k : useSecond d.op.code (d.letterAt 2)
    · exact ⟨(m k).2.1,(m k).2.2.1⟩
    rw [directTime,ite_eq_right k]
    omega
  · intro y
    have k := m (of_decide_eq_true y)
    exact ⟨k.2.1,k.2.2.2⟩
  intro y
  rw [z]
  exact (x.prior_H h b (of_decide_eq_true y)).2

theorem Tile.direct_four (w : d.op.width = 4) (a : d.letterAt 2 = 1)
    (k : Immediate (d.letterAt 3) ∧ Outgoing (d.letterAt 3)) (m : ¬useSecond d.op.code 1)
    (r : d.op.rule.gross = 5+(directLeft d.op.code).toNat) :
    d.DirectBack true true true := by
  have x := s.compact
  have l : 3 < d.op.width := by omega
  have z : d.localBoard.duration = d.elapsed 4 := by rw [x.duration h,w]
  have t : d.directTime = d.elapsed 2+3 := by rw [directTime,a,ite_eq_right m]
  have := h.elapsed_even (show 2 ≤ d.op.width by omega)
  obtain ⟨q,g⟩ := x.one_H h (by omega) a
  change d.elapsed 3 = d.elapsed 2+2 at q
  obtain ⟨e,f⟩ := x.prior_H h l k.2
  change d.elapsed 3+4 ≤ d.elapsed 4 at e
  have y : d.localBoard.H (d.localBoard.duration-1) := by rw [z]; exact f
  refine ⟨g,by omega,by omega,by intro; omega,?_,fun _ => y,?_,?_⟩
  · intro _
    refine ⟨by omega,?_⟩
    rw [show d.directTime = d.elapsed 3+1 by omega]
    exact x.next_H h l k.1
  · intro _
    rw [← q]
    exact ⟨by omega,x.original_H h l.le,y⟩
  simp only [Bool.toNat_true]; omega

end
end CubicHP.Ratio.Frontier.Interval.Edit.Job
