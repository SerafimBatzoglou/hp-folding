module
public import TriAPX.SweepDisks

/-! Both anchor visits in backbone order have the same direction
bit and the same placement in the third hexagon. -/
@[expose] public section
namespace TriAPX.Patch
namespace Anchors.Insert
open Slots
variable {k : ℕ} {S : GuardScale k} {A : Anchors S} (I : A.Insert)

theorem mirrorMark (b : A.Key) (s t : ℤ) :
    (I.T.offset : ℤ)+I.data.s-((I.data.pos b : ℤ)-1+
      (Strip.steps (A.tag b)-s))-t = (I.inner b : ℤ)-1+s-t := by
  have h := I.data.stop b
  rw [I.label] at h
  simp only [inner,Triples.mirror,I.label,Strip.steps]
  omega

end Anchors.Insert

namespace Dimensions
variable (P : Dimensions) (b : P.anchors.Key)

def markerOrigin :=
  originAt b.1 (P.relative b.1 b.2) (P.anchors.tag b) + P.midpoint

def markerSite (top : Bool) (s : ℤ) :=
  Strip.walk (P.anchors.tag b) top b.1 s + P.markerOrigin b

theorem markReverse (s : ℤ) :
    P.markAt b.1 false b.2 (Strip.steps (P.anchors.tag b)-s) + P.midpoint =
      P.markerSite b false s := by
  have e : (!(heading b.1 false)) = b.1 := by cases b.1 <;> rfl
  change Strip.walk (P.anchors.tag b) false (heading b.1 false)
    (Strip.steps (P.anchors.tag b)-s) + _ + _ = _
  rw [Strip.flip_clock,e,add_assoc]
  rfl

theorem markForward (s : ℤ) :
    P.markAt b.1 true b.2 s + P.midpoint = P.markerSite b true s := by
  have e : heading b.1 true = b.1 := by cases b.1 <;> rfl
  simp only [markAt,e,add_assoc]
  rfl

def wallPath (f : Bool) := (P.roofLine f).shift P.midpoint

theorem wallMark (n : ℕ) {s : ℤ} (l : 0 ≤ s) (r : s ≤ Strip.steps (P.anchors.tag b)) :
    (P.wallPath b.1).Shows
      ((P.anchors.start n b : ℤ)-1+s-P.roofStart b.1 n) (P.markerSite b true s) := by
  rw [(P.anchors.window n b).1,add_sub_cancel_right,add_sub_right_comm]
  obtain ⟨u,v,e⟩ := P.roofRead b.1 n (i := b.2) b.2.isLt l r
  exact ⟨u,v,(congrArg (· + P.midpoint) e).trans (P.markForward b s)⟩

end Dimensions

namespace Single
variable (A : Single) (a : Assignment A.v)

theorem sweptMark (b : A.P.anchors.Key) {s : ℤ} (l : 0 ≤ s)
    (r : s ≤ Strip.steps (A.P.anchors.tag b)) :
    (A.sweptPath a).Shows ((A.rail.J.inner b : ℤ)-1+s-A.sweepStart)
      (A.P.markerSite b false s) := by
  have p := A.sweptRead a (A.insertMark a b (s := Strip.steps (A.P.anchors.tag b)-s)
    (by omega) (by omega))
  rw [A.rail.J.mirrorMark,A.P.markReverse] at p
  exact p

end Single
end TriAPX.Patch
