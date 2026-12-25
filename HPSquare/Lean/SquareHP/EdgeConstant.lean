module

public import SquareHP.UnusedSide

/-! Traverse the innermost row of faces next to an untouched side.
    Every separating edge has one endpoint on the side itself. -/
@[expose] public section
namespace SquareHP
open Flux Quadrant

theorem tip_inside {r : ℤ} (pos : 0 < r) (o : ℤ) (b : Bool) :
    o-r ≤ tip b o r ∧ tip b o r < o+r := by unfold tip; split <;> omega

namespace Fold.Crossing
variable {w : Word} {f : Fold w} {o : Site} {r : ℤ} {a b : ℕ} {F : Site → ℤ}
  (C : f.Crossing o r a b F)
include C

theorem along_x (pos : 0 < r) {s : Bool}
    (l : (f.atTime a).1 ≠ extreme s o.1 r) (h : (f.atTime b).1 ≠ extreme s o.1 r)
    (y : Bool) : F (cornerFace o r (s,y)) = F (tip s o.1 r,o.2-r) := by
  let i := tip s o.1 r
  have hi := tip_inside pos o.1 s
  have hy := tip_inside pos o.2 y
  symm
  apply Scan.propagate (fun j => F (i,j)) hy.1
  intro j u v
  have adj : Adj (i,j) (i+1,j) := by simp [Adj,dirs,Prod.mk_sub_mk]
  have p : left (i,j) (i+1,j) = (i,j) := by simp [left]
  have q : left (i+1,j) (i,j) = (i,j-1) := by simp [left,south]
  have t := C.zero adj (by rw [p]; exact ⟨hi.1,hi.2,u.le,v.trans_lt hy.2⟩)
    (by rw [q]; exact ⟨hi.1,hi.2,by omega,by omega⟩)
    (C.untouched (P := fun x => x.1 = extreme s o.1 r) l h
      (by intro x eq; unfold supDist; rw [eq]; unfold extreme; split <;> omega)
      (show i = extreme s o.1 r ∨ i+1 = extreme s o.1 r by
        unfold i tip extreme; split <;> omega))
  rw [p,q] at t
  exact t.symm

theorem along_y (pos : 0 < r) {s : Bool}
    (l : (f.atTime a).2 ≠ extreme s o.2 r) (h : (f.atTime b).2 ≠ extreme s o.2 r)
    (x : Bool) : F (cornerFace o r (x,s)) = F (o.1-r,tip s o.2 r) := by
  let j := tip s o.2 r
  have hj := tip_inside pos o.2 s
  have hx := tip_inside pos o.1 x
  symm
  apply Scan.propagate (fun i => F (i,j)) hx.1
  intro i u v
  have adj : Adj (i,j) (i,j+1) := by simp [Adj,dirs,Prod.mk_sub_mk]
  have p : left (i,j) (i,j+1) = (i-1,j) := by simp [left,west]
  have q : left (i,j+1) (i,j) = (i,j) := by simp [left]
  have t := C.zero adj (by rw [p]; exact ⟨by omega,by omega,hj.1,hj.2⟩)
    (by rw [q]; exact ⟨u.le,v.trans_lt hx.2,hj.1,hj.2⟩)
    (C.untouched (P := fun y => y.2 = extreme s o.2 r) l h
      (by intro y eq; unfold supDist; rw [eq]; unfold extreme; split <;> omega)
      (show j = extreme s o.2 r ∨ j+1 = extreme s o.2 r by
        unfold j tip extreme; split <;> omega))
  rw [p,q] at t
  exact t

end Fold.Crossing
end SquareHP
