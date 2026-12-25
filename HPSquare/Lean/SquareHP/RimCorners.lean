module

public import SquareHP.Quadrant

/-! A single clean column supplies two points of the actual boundary
    near the two ends of the column. Use both extreme strips. -/
@[expose] public section
namespace SquareHP
open Flux

def Box.ideal (D : Box) (z : ℤ) (s : Signs) : Site :=
  (D.x0 + if s.1 then z else 0, D.y0 + if s.2 then z else 0)

theorem Box.triangle (x y z : Site) : Box.dist x z ≤ Box.dist x y + Box.dist y z := by
  unfold Box.dist
  omega

namespace Rails.Size.Program.Cell
variable {s : Size} {B : s.Program} {f : Fold B.schedule.tape.word}
  (C : B.Cell f) {D : Box} {z d : ℤ}

theorem jump_on_rim {i u : ℤ} (j : C.value (i,u-1) ≠ C.value (i,u)) :
    (i,u) ∈ C.rim := by
  have a : Adj (i,u) (i+1,u) := by simp [Adj,dirs,Prod.mk_sub_mk]
  have t : jump C.value (i,u) (i+1,u) ≠ 0 := by
    simpa [jump,left,south,sub_eq_zero] using Ne.symm j
  exact (C.support _ _ a t).1

theorem representative (G : Scan.Budget C.value C.contour D d) (F : D.Filled C.region z d)
    (a : Signs) : ∃ p ∈ C.rim, Box.dist p (D.ideal z a) ≤ 4*d := by
  obtain ⟨x,y⟩ := a
  let lo := if x then D.x1-d else D.x0
  have w := G.wide
  have pos := G.pos
  unfold Box.width at w
  obtain ⟨i,l,h,g⟩ := G.find false lo (by change D.x0 ≤ lo; unfold lo; split <;> omega)
    (by change lo+d ≤ D.x1; unfold lo; split <;> omega)
  obtain ⟨u,v,p,q,r,t,_,_,_,j,k⟩ := g
  have wid := F.width
  have hei := F.height
  unfold Box.width at wid
  unfold Box.height at hei
  change D.y0 ≤ u at p
  change u < D.y0 + d at q
  change D.y1 - d < v at r
  change v ≤ D.y1 at t
  have px : -2*d ≤ i-(D.x0 + if x then z else 0) ∧
      i-(D.x0 + if x then z else 0) ≤ 2*d := by
    unfold lo at l h
    split_ifs at * <;> omega
  cases y
  · refine ⟨(i,u),C.jump_on_rim j,?_⟩
    simp only [Box.dist,Box.ideal,Bool.false_eq_true,↓reduceIte]
    omega
  · refine ⟨(i,v),C.jump_on_rim k,?_⟩
    simp only [Box.dist,Box.ideal,↓reduceIte]
    omega

end Rails.Size.Program.Cell
end SquareHP
