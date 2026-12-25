module
public import TriAPX.TourTraces

/-! Translate the complete third-sector route into the hub. -/
@[expose] public section
namespace TriAPX.Patch

def Outline.dropBy (C : Outline) : Site := (0,-3*C.k-C.r)

namespace Tour
variable {k : ℕ} {C : Outline} {M : Schedule k} (T : Tour C M)

theorem placedEnds :
    (T.all.path.shift C.dropBy).start = (-C.e,-C.k) ∧
    (T.all.path.shift C.dropBy).finish = (C.e,-C.r-2*C.k+(-3*C.k-C.r)) := by
  change T.all.path.start+C.dropBy = _ ∧ T.all.path.finish+C.dropBy = _
  rw [T.all.start,T.all.finish]
  simp only [Outline.dropBy,Prod.mk_add_mk,add_zero,Prod.mk.injEq,and_true,true_and]
  ring

theorem placedBounds {z : Site} (h : (T.all.path.shift C.dropBy).visits z) :
    -C.r-2*C.k+(-3*C.k-C.r) ≤ z.2 ∧ z.2 ≤ -C.k ∧ C.k-C.e ≤ z.1-z.2 ∧
      (z.2 = -C.k → z.1 = -C.e) := by
  have g := C.clearance (T.all.sites ((Route.shifted ..).mp h))
  simp only [Outline.dropBy,Prod.fst_sub,Prod.snd_sub] at g
  omega

def crown (H : Hub) (kEq : H.K = C.k) (eEq : H.e = C.e) : H.Crown where
  path := T.all.path.shift C.dropBy
  start := by rw [kEq,eEq,T.placedEnds.1]
  exit := by rw [T.placedEnds.2,eEq]
  sites _ h := by rw [eEq,kEq]; exact (T.placedBounds h).2
  low _ h _ := by rw [T.placedEnds.2]; exact (T.placedBounds h).1

end Tour

namespace Schedule.Scene
variable {k : ℕ} {M : Schedule k} {P : Route} (V : M.Scene P)

def shift (v : Site) : M.Scene (P.shift v) where
  length := V.length
  put d z := V.put d z+v
  inj d := fun _ _ h => V.inj d (add_right_cancel h)
  step d x y h := by rw [Adj,add_sub_add_right_eq_sub]; exact V.step d x y h
  read d b t l u := congrArg (· + v) (V.read d b t l u)

end Schedule.Scene
end TriAPX.Patch
