module
public import TriAPX.MiddlePath

/-! Horizontal wall paths, ordered eastward or westward. Allow one
extra row above the baseline, strictly between the endpoint columns. -/
@[expose] public section
namespace TriAPX.Patch

structure RoofRun (f : Bool) (y l r : ℤ) where
  path : Route
  start : path.start = (orderX f l,y)
  finish : path.finish = (orderX f r,y)
  sites : ∀ {z}, path.visits z →
    l ≤ orderX f z.1 ∧ orderX f z.1 ≤ r ∧ y ≤ z.2 ∧ z.2 ≤ y+1 ∧
      (orderX f z.1 = l ∨ orderX f z.1 = r → z.2 = y)

namespace RoofRun
variable {f : Bool} {y l r b : ℤ} (A : RoofRun f y l r) (B : RoofRun f y r b)

def flat (f : Bool) (y : ℤ) (h : l ≤ r) : RoofRun f y l r where
  path := {
    len := r-l
    atTime t := (orderX f (l+t),y)
    nonneg := sub_nonneg.mpr h
    step := by
      intro i _ _
      cases f <;> simp [Adj,dirs,orderX]
    simple := by
      intro i _ _ j _ _ e
      cases f <;> simp [orderX] at e <;> exact e }
  start := by simp [Route.start]
  finish := by simp [Route.finish]
  sites m := by
    obtain ⟨i,u,v,rfl⟩ := m
    change i ≤ r-l at v
    simp [orderInv]
    omega

include A in
theorem ordered : l ≤ r := by
  have q := A.sites (z := A.path.start) ⟨0,le_rfl,A.path.nonneg,rfl⟩
  exact q.1.trans q.2.1

theorem meet : A.path.Meets B.path where
  edge := A.finish.trans B.start.symm
  overlap z m n := by
    have a := A.sites m
    have e := le_antisymm a.2.1 (B.sites n).1
    rw [A.finish]
    exact Prod.ext ((orderInv f z.1).symm.trans (congrArg (orderX f) e))
      (a.2.2.2.2 (Or.inr e))

def join : RoofRun f y l b where
  path := A.path.append B.path (A.meet B)
  start := (Route.append_start ..).trans A.start
  finish := (Route.append_finish ..).trans B.finish
  sites m := by
    rw [Route.append_visits] at m
    have := A.ordered
    have := B.ordered
    rcases m with h|h
    · have := A.sites h; omega
    have := B.sites h; omega

variable {x z : ℤ} (p : x ≤ l) (q : r ≤ z)

def extend := ((flat f y p).join A).join (flat f y q)

theorem extendLen : (A.extend p q).path.len = l-x+A.path.len+(z-r) := rfl

theorem extendAt {s : ℤ} {v : Site} (m : A.path.Shows s v) :
    (A.extend p q).path.Shows (l-x+s) v :=
  (m.add ((flat f y p).meet A)).keep (((flat f y p).join A).meet (flat f y q))

end RoofRun
end TriAPX.Patch
