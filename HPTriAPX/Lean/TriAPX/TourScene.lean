module
public import TriAPX.FitTour

/-! Read the actual patch lines on the assembled route. -/
@[expose] public section
namespace TriAPX.Patch

namespace Tour
variable {k : ℕ} {C : Outline} {M : Schedule k} (T : Tour C M)

def guard (d : Fin 3) (b : Bool) : Route :=
  if b then ![T.aOut.path,T.bOut.path,T.pOut.path] d
  else ![T.aIn.path,T.bIn.path,T.pIn.path] d

theorem readGuard (d : Fin 3) (b : Bool) {t : ℤ} {z : Site}
    (h : (T.guard d b).Shows t z) :
    T.all.path.Shows ((M.start d (side d b) : ℤ)+t) z := by
  have e : (T.guard d b).Shows
      ((M.start d (side d b) : ℤ)+t-(M.start d (side d b) : ℤ)) z := by
    rwa [add_sub_cancel_left]
  fin_cases d <;> cases b
  · exact T.readAIn e
  · exact T.readAOut e
  · exact T.readBIn e
  · exact T.readBOut e
  · exact T.readPIn e
  exact T.readPOut e

end Tour

namespace Dimensions
variable (P : Dimensions) (n : ℕ) (G : P.centerLeg (P.anchors.schedule n))

theorem filledGuard (d : Fin 3) (b : Bool) : (P.fill n G).guard d b = P.guardRow d b := by
  fin_cases d <;> cases b <;> rfl

def scene : (P.anchors.schedule n).Scene (P.fill n G).all.path where
  length := (P.fill n G).length.symm
  put := P.guardPlace
  inj := P.guardOne
  step := P.guardEdge
  read d b t l u := by
    have m : ((P.fill n G).guard d b).Shows t
        (P.guardPlace d (((line d).row b (Patch.side d b) P.k).atTime t)) := by
      rw [P.filledGuard]
      refine ⟨l,?_,P.guardRead d b t⟩
      rw [P.guardLen]
      exact u.trans_eq ((line d).size P.k).symm
    exact ((P.fill n G).readGuard d b m).2.2

theorem filledUpper (b : P.anchors.Key) {s : ℤ} (l : 0 ≤ s)
    (r : s ≤ Strip.steps (P.anchors.tag b)) :
    (P.fill n G).all.path.Shows ((P.anchors.start n b : ℤ)-1+s) (P.markerSite b true s) := by
  rcases b with ⟨f,i⟩
  cases f
  · exact (P.fill n G).readWest (P.returnRead n i l r)
  exact (P.fill n G).readEast (P.outwardRead n i l r)

end Dimensions
end TriAPX.Patch
