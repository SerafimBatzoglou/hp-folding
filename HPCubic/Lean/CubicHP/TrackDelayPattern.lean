module

public import CubicHP.TrackSecond

/-! A delay can be cut before its reset, but a paid delay
always retains more than the two initial intervals. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit.Job
open Opt Slide
noncomputable section

variable {d : Job}

structure DelayFacts (d : Job) : Prop where
  clean : d.Unedited
  room : 2 < d.width
  extent : 4 ≤ d.op.width
  mid : entry d.stock (d.base+1) ∈ [3,13]
  cap : d.op.rule.gross = 2
  reset : d.localBoard.Exit d.free true

theorem Core.delay_facts (h : d.Core) (c : d.op.code = 3) : d.DelayFacts := by
  have f : d.Unedited ∧ d.op.rule.anchor = 1 ∧ d.op.rule.direct = false ∧
      d.op.rule.gross = 2 := by
    unfold Unedited Action.rule
    rw [c]
    exact ⟨⟨rfl,rfl⟩,rfl,rfl,rfl⟩
  obtain ⟨u,m,v,g⟩ := f
  have s := h.known.special_rule c (by decide)
  change scan true [anyLetter,three,fun x => !(short x)] d.atoms at s
  obtain ⟨x,w,a,_,s⟩ := scan_cons s
  obtain ⟨y,p,b,r,s⟩ := scan_cons s
  obtain ⟨z,q,k,_,s⟩ := scan_cons s
  obtain ⟨l,t⟩ := (reset_iff.mp (show Opt.reset q from s)).last_short
  have e := h.known.size
  rw [a,b,k] at e
  simp only [List.length_cons] at e
  have room : 2 < d.width := by
    rcases h.known.fragment.right with j|j
    · rw [u.length] at j; omega
    have := (h.known.primary h.main).2.2
    have := h.known.live.add_width
    omega
  refine ⟨u,room,by omega,?_,g,⟨room,h.known.tail_zero room.le v m,?_⟩⟩
  · rw [← d.atom_eq (show 1 < d.op.width by omega),a,b]
    exact List.contains_iff_mem.mp r
  apply h.reset u
  rw [a,b,k,entry,show d.op.width-1 = (q.length-1)+1+1+1 by omega]
  simpa only [entry,List.getElem?_cons_succ] using t

end
end CubicHP.Ratio.Frontier.Interval.Edit.Job
