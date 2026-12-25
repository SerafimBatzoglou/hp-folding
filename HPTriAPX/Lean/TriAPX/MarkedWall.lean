module
public import TriAPX.RoofRun

/-! The padded upper visits form a RoofRun in third-frame coordinates. -/
@[expose] public section
namespace TriAPX.Patch

theorem orderAdd (f : Bool) (x y : ℤ) : orderX f (x+y) = orderX f x+orderX f y := by
  cases f <;> simp [orderX,add_comm]

namespace Dimensions
variable (P : Dimensions) (f : Bool)

def wallFirst := orderX f (P.R/2)+(P.roofGroup f).loc 0
def wallLast := P.wallFirst f+(P.roofGroup f).span

theorem wallEnds :
    (P.wallPath f).start = (orderX f (P.wallFirst f-10),P.R) ∧
    (P.wallPath f).finish = (orderX f (P.wallLast f+10),P.R) := by
  have e := (P.roofGroup f).pathEnds true
  have g : (P.roofGroup f).f = f := rfl
  rw [g] at e
  change ((P.roofGroup f).path true).start+P.midpoint = _ ∧
    ((P.roofGroup f).path true).finish+P.midpoint = _
  rw [e.1,e.2]
  cases f <;> simp [orderX,wallFirst,wallLast,midpoint,wallY,Prod.ext_iff] <;> omega

theorem wallBox {z : Site} (m : (P.wallPath f).visits z) :
    P.wallFirst f-10 ≤ orderX f z.1 ∧ orderX f z.1 ≤ P.wallLast f+10 ∧
    P.R ≤ z.2 ∧ z.2 ≤ P.R+1 ∧
    (z.2 ≠ P.R → P.wallFirst f ≤ orderX f z.1 ∧ orderX f z.1 ≤ P.wallLast f) := by
  rw [wallPath,Route.shifted] at m
  have e := (P.roofGroup f).pathBox true m
  have g : (P.roofGroup f).f = f := rfl
  rw [g] at e
  cases f <;> simp only [wallLast,wallFirst,midpoint,Prod.fst_sub,Prod.snd_sub,orderX,wallY,
    Bool.false_eq_true,ite_true,ite_false] at e ⊢ <;> omega

def markedWall : RoofRun f P.R (P.wallFirst f-10) (P.wallLast f+10) where
  path := P.wallPath f
  start := (P.wallEnds f).1
  finish := (P.wallEnds f).2
  sites m := by
    have := P.wallBox f m
    omega

theorem firstRef : P.wallFirst f = orderX f (P.R/2+P.relative f 0) := by
  rw [wallFirst,P.roofLoc,orderAdd]

theorem lastRef :
    P.wallLast f = orderX f (P.R/2+P.relative f (P.count f-1))+P.stripWidth f (P.count f-1) := by
  have n : (P.roofGroup f).n = P.count f := rfl
  have w (i : ℕ) : (P.roofGroup f).w i = P.stripWidth f i := by
    simp only [Group.w,roofGroup,zero_add]
  rw [wallLast,wallFirst,Group.span,n,w,P.roofLoc,P.roofLoc,orderAdd]
  ring

end Dimensions
end TriAPX.Patch
