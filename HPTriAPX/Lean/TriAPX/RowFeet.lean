module
public import TriAPX.RowReading

/-! Match the ordinary row endpoints to the feet at the adjacent
turns. The far end may be the first socket of the left floor group. -/
@[expose] public section
namespace TriAPX.Patch
namespace Dimensions
variable (P : Dimensions)

def turnX (t : ℕ) := P.relative (side t) (P.atTurn t)
def innerFoot (t : ℕ) := if side t then P.turnX t-10 else P.turnX t+10
def singleFoot (t : ℕ) :=
  if side t then P.turnX t + P.tw t+10 else P.turnX t - P.tw t-10

theorem turnX_eq {t : ℕ} (h : t ≤ P.q+1) :
    P.turnX t = if side t then P.Z+P.outward t else -P.outward t := by
  have p := P.turnSocket (j := 0) h (by have := P.counts; unfold copies; split <;> omega)
  have z : P.delta 0 = 0 := by simp [delta]
  rw [Nat.add_zero,z,add_zero] at p
  exact add_left_cancel (a := P.R/2) p

namespace Lane
variable {P} (r : Lane P)

theorem turnFeet :
    (if r.forward then r.right else r.left) = P.singleFoot (r.i-1) ∧
    (if r.forward then r.left else r.right) = P.innerFoot r.i := by
  have l := (r.sides false).1
  have q := (r.sides true).1
  cases e : r.forward <;>
    simp only [turnAt,e,Bool.false_eq_true,Bool.true_eq_false,ite_false,ite_true] at l q <;>
    simp only [left,right,singleFoot,innerFoot,turnX,tw,x,width,ix,turnAt,e,l,q,
      Bool.false_eq_true,Bool.true_eq_false,ite_false,ite_true] <;> trivial

theorem walls : -P.west < r.left ∧ r.right < P.east := by
  have h : P.N ≤ r.ix true := (r.range true).1
  have t := r.feet
  simp only [abs_le,x,relative,Bool.false_eq_true,ite_false,ite_true,not_lt.mpr h] at t
  have := P.limits false (r.range false).1 (r.range false).2
  have := P.limits true (r.range true).1 (r.range true).2
  have := P.widthBound true (r.ix true)
  have := P.widthBound false (r.ix false)
  have := P.room
  have := P.buffer
  unfold east
  omega

end Lane
end Dimensions

namespace Single
open Dimensions
variable (A : Single) (a : Assignment A.v) (t : Fin A.P.q)

theorem endpoints :
    (A.rowRun a t).start = (A.P.singleFoot t,-1) ∧
    (A.rowRun a t).finish = (A.P.innerFoot (t.val+1),-1) := by
  have p := (A.assignment a t).runEnds
  have f := (A.rows t).r.turnFeet
  rw [f.1,f.2,A.rowNumber,Nat.add_sub_cancel] at p
  exact p

theorem rowBoundsAt {z : Site} (m : (A.rowRun a t).visits z) :
    -A.P.west < z.1 ∧ z.1 < A.P.east ∧ -A.P.H < z.2 ∧ z.2 ≤ -1 ∧
    (z.2 = -1 → z = (A.rowRun a t).start ∨ z = (A.rowRun a t).finish) := by
  have u := (A.assignment a t).box ((A.assignment a t).walkSites.mp m)
  have w := (A.rows t).r.walls
  have y := (A.P.inside ((A.rows t).r.valid.2.trans (Nat.le_succ _))).1
  refine ⟨w.1.trans_le u.1,u.2.1.trans_lt w.2,y.trans_le u.2.2.2.1,u.2.2.2.2.1,?_⟩
  intro e
  have p := u.2.2.2.2.2 e
  change z = (A.assignment a t).run.start ∨ z = (A.assignment a t).run.finish
  rw [((A.assignment a t).runEnds).1,((A.assignment a t).runEnds).2]
  split <;> simp only [Prod.ext_iff,e,and_true]
  · exact p.symm
  exact p

end Single
end TriAPX.Patch
