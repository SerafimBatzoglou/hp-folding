module

public import HP3D.SixExtract

/-! Lift the alternating mark rule to interleaved rows. A sample segment of positive column count supplies such a panel in either traversal direction. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns FaceRows
namespace Parse

def applyMarks : Line → Bool → Bool → Line
  | .last c,f,b => .last (c.assign f b false)
  | .cons c w l,f,b =>
    .cons (c.assign f b (leftCut l.chunks)) w (applyMarks l (!f) c.cutR)

theorem mark_data (l : Line) (f b : Bool) :
    (applyMarks l f b).chunks = arrange l.chunks f b ∧
    (applyMarks l f b).word = l.word ∧ (Exact l → Exact (applyMarks l f b)) := by
  induction l generalizing f b with
  | last c => exact ⟨rfl,rfl,fun _ => trivial⟩
  | cons c w l ih =>
    obtain ⟨t,g,y⟩ := ih (!f) c.cutR
    simp only [applyMarks,Line.chunks,Line.word,Exact,arrange,t,g]
    exact ⟨trivial,rfl,fun h => ⟨h.1,y h.2⟩⟩

def Done (l : Line) :=
  Exact l ∧ Planned l.chunks true ∧ noLeft l.chunks ∧ noRight l.chunks

theorem complete {w : Gaps} (h : 0 < Columns.span w) :
    ∃ p l q, Part w p l q ∧ Done l := by
  obtain ⟨p,l,q,d,a,e,b⟩ := extract w h
  obtain ⟨t,v,g⟩ := mark_data l true false
  have c := g e
  refine ⟨p,_,q,⟨by rwa [v],a,c,b⟩,c,?_⟩
  rw [t]
  exact ⟨schedule ..,bounded ..⟩

theorem valid {l : Line} {f : Bool} (h : Exact l) (d : Planned l.chunks f) :
    regular l := by
  induction l generalizing f with
  | last => trivial
  | cons c w l ih =>
    rw [Line.chunks] at d
    refine ⟨⟨h.1.buffer.1,h.1.buffer.2,?_⟩,ih h.2 d.tail⟩
    cases l <;> exact d.1

def orient (rev : Bool) (a : Gaps) := if rev then a.reverse else a

theorem span_orient (rev : Bool) (a : Gaps) :
    Columns.span (orient rev a) = Columns.span a := by
  cases rev <;> simp [orient,Columns.span,reverse,emitted,List.map_reverse]

theorem panel {t : Sample} {i n : ℕ} (e : i+n ≤ t.len)
    (g : 0 < Columns.span (t.partWord i n)) (rev : Bool) :
    ∃ (r : Panel t) (p q : Gaps), r.x=0 ∧ r.rev=rev ∧ r.start=i ∧ r.len=n ∧
      Part (orient rev (t.partWord i n)) p r.line q ∧ Done r.line ∧ regular r.line := by
  obtain ⟨p,l,q,h,d⟩ := complete (w:=orient rev (t.partWord i n)) (by rwa [span_orient])
  have m : l.Match (t.partWord i n) rev := by
    have f := h.kept
    cases rev
    · exact f
    simp only [orient,ite_true,reverse,List.filter_reverse] at f
    simp [Line.Match,Line.stream,← f]
  exact ⟨⟨l,0,rev,i,n,e,m⟩,p,q,rfl,rfl,rfl,rfl,h,d,valid d.1 d.2.1⟩

end Parse

end Tiles

end HP3D.Profile.Runs
