module
public import TriAPX.MarkerPose

/-! One padded route works on both levels of the marker groups. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions
open Strip
variable (P : Dimensions)

def markAt (f top : Bool) (i : ℕ) (t : ℤ) :=
  let j : ℤ := markLabel P.count f i
  walk j top (heading f top) t + originAt f (P.relative f i) j

namespace Group
variable {P} (G : P.Group) (top : Bool)

def path := (G.line.padded (heading G.f top) G.n).placed
  (panel G.f (G.x 0)) (panelOne _ _) (panelEdge _ _)

theorem pathLen : (G.path top).len = G.duration+20 :=
  (G.line.paddedEnds (heading G.f top) G.n).2.2.trans G.length

theorem pathEnds :
    (G.path top).start = (orderX G.f (G.loc 0-10),wallY top) ∧
    (G.path top).finish = (orderX G.f (G.loc 0+G.span+10),wallY top) := by
  have u := G.line.paddedEnds (heading G.f top) G.n
  have g := panelEnds G.f top (G.x 0) G.span
  rw [Line.socket,G.last.1,G.last.2] at u
  exact ⟨(congrArg (panel G.f (G.x 0)) u.1).trans g.1,
    (congrArg (panel G.f (G.x 0)) u.2.1).trans g.2⟩

theorem pathBox {z : Site} (m : (G.path top).visits z) :
    G.loc 0-10 ≤ orderX G.f z.1 ∧ orderX G.f z.1 ≤ G.loc 0+G.span+10 ∧
    (if top then 0 ≤ z.2 ∧ z.2 ≤ 1 else -2 ≤ z.2 ∧ z.2 ≤ -1) ∧
    (z.2 ≠ wallY top → G.loc 0 ≤ orderX G.f z.1 ∧ orderX G.f z.1 ≤ G.loc 0+G.span) := by
  obtain ⟨i,l,r,rfl⟩ := m
  have u := G.line.paddedSites (heading G.f top) G.n ⟨i,l,r,rfl⟩
  have a : G.line.gap 0 = 10 := rfl
  rw [Line.socket,G.last.1,G.last.2,a] at u
  exact panelBox G.f top (G.x 0) G.span u.1 u.2.1 u.2.2.1 u.2.2.2

theorem pathTrace {i : ℕ} (h : i < G.n) {t : ℤ} (l : 0 ≤ t)
    (r : t ≤ steps (markLabel P.count G.f (G.first+i))) :
    (G.path top).atTime (10+G.arrival i+t) = P.markAt G.f top (G.first+i) t := by
  have u := G.line.paddedTrace (heading G.f top) G.n h l r
  rw [G.reading h,Line.shift,G.socket h] at u
  exact (congrArg (panel G.f (G.x 0)) u).trans
    (panelAt G.f top (G.x 0) (G.x i) (G.line.label i) t)

theorem pathWindow {i : ℕ} (h : i < G.n) {t : ℤ} (l : 0 ≤ t)
    (r : t ≤ steps (markLabel P.count G.f (G.first+i))) :
    0 ≤ 10+G.arrival i+t ∧ 10+G.arrival i+t ≤ (G.path top).len := by
  have a := G.line.fits G.n h r
  have b := G.line.tick_pos i
  have c := G.line.space G.n
  rw [G.reading h] at a b
  rw [G.pathLen,←G.length,Line.tick]
  omega

end Group
end TriAPX.Patch.Dimensions
