module
public import TriAPX.BodyClear

/-! Every ordinary row is a simple path, disjoint from the other
ordinary rows and from every supply disk. All are read in insert order. -/
@[expose] public section
namespace TriAPX.Patch.Single
open Dimensions Formula
variable {A : Single} {a : Assignment A.v} {B C : A.P.Program A.C} {z : Site}

namespace Assigned
variable (D : A.Assigned a B)

theorem box (m : D.walk.path.visits z) :
    B.r.left ≤ z.1 ∧ z.1 ≤ B.r.right ∧ z.1-z.2 ≤ B.r.right+1 ∧
    A.P.height B.r.i ≤ z.2 ∧ z.2 ≤ -1 ∧
    (z.2 = -1 → z.1 = B.r.left ∨ z.1 = B.r.right) := by
  have l : B.r.left < B.r.right+A.P.height B.r.i+1 := D.walk.space
  have k : A.P.height B.r.i < -1 := D.walk.low
  rcases D.walk.parts m with h|h|h
  · have d : z.1 = B.r.left ∧ A.P.height B.r.i ≤ z.2 ∧ z.2 ≤ -1 := D.walk.downSites h
    omega
  · have := D.bodyHeight h
    have p : B.r.left ≤ z.1 ∧ z.1 ≤ B.r.foot := ⟨(D.body.sites h).1,(D.body.sites h).2.1⟩
    unfold Lane.foot at p
    omega
  have d : z.1-z.2 = B.r.right+1 ∧ A.P.height B.r.i ≤ z.2 ∧ z.2 ≤ -1 ∧
      B.r.right+A.P.height B.r.i+1 ≤ z.1 ∧ z.1 ≤ B.r.right := D.walk.diagonal h
  omega

theorem apart (E : A.Assigned a C) (lt : B.r.i < C.r.i)
    (m : D.walk.path.visits z) (n : E.walk.path.visits z) : False := by
  have p := D.box m
  rcases E.walk.parts n with h|h|h
  · have e : z.1 = C.r.left := (E.walk.downSites h).1
    exact (B.r.fartherLeft C.r lt).not_ge (p.1.trans_eq e)
  · exact D.laterBody E lt m h
  have e : z.1-z.2 = C.r.right+1 := (E.walk.diagonal h).1
  have := B.r.fartherRight C.r lt
  omega

theorem avoids (m : D.walk.path.visits z) (i : Fin A.P.N)
    (s : (A.supplyRun a i).visits z) : False := by
  have g := (A.supplyBox a i s).1
  rw [abs_le] at g
  have := A.P.gateBounds i.isLt
  have := B.r.baseRoom
  have := A.P.room
  rcases D.walk.parts m with h|h|h
  · have e : z.1 = B.r.left := (D.walk.downSites h).1
    omega
  · exact D.bodySupply h i s
  have e : B.r.foot ≤ z.1 := (D.walk.diagonal h).2.2.2.1
  omega

theorem walkSites : D.run.visits z ↔ D.walk.path.visits z := Route.readSites ..

end Assigned

variable (A a)

def rowRun (t : Fin A.P.q) := (A.assignment a t).run

theorem rowNumber (t : Fin A.P.q) : (A.rows t).r.i = t.val+1 := by
  have y : (A.rows t).r.i-1 = t.val := A.table.timed t
  have := (A.rows t).r.valid
  omega

theorem rowTime (t : Fin A.P.q) : (A.rowRun a t).len = A.rail.rowLen t :=
  (A.assignment a t).runLen.trans (A.table.row t).symm

theorem rowDisjoint {t u : Fin A.P.q} (ne : t ≠ u)
    (h : (A.rowRun a t).visits z) (k : (A.rowRun a u).visits z) : False := by
  have x := (A.assignment a t).walkSites.mp h
  have y := (A.assignment a u).walkSites.mp k
  have := A.rowNumber t
  have := A.rowNumber u
  rcases lt_or_gt_of_ne ne with l|l
  · exact (A.assignment a t).apart (A.assignment a u) (by omega) x y
  exact (A.assignment a u).apart (A.assignment a t) (by omega) y x

theorem rowSupply {t : Fin A.P.q} (h : (A.rowRun a t).visits z) (i : Fin A.P.N) :
    ¬(A.supplyRun a i).visits z :=
  (A.assignment a t).avoids ((A.assignment a t).walkSites.mp h) i

end TriAPX.Patch.Single
