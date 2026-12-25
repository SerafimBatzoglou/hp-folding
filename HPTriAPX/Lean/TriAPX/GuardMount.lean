module
public import TriAPX.RimClock

/-! Place the three guard patches. At B take a half-turn and reverse
each traversal. Physical upper and lower names are local to the patch. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions
variable (P : Dimensions) (d : Fin 3) (b : Bool)

def mountAt (z : Site) :=
  if d = 1 then ((0,-P.R) : Site)-z else z+(if d = 0 then P.R/2 else 0,P.R)

theorem mountOne : Function.Injective (P.mountAt d) := by
  intro x y e
  unfold mountAt at e
  split at e
  · exact sub_right_inj.mp e
  exact add_right_cancel e

theorem mountEdge (x y : Site) (h : Adj x y) : Adj (P.mountAt d x) (P.mountAt d y) := by
  unfold mountAt
  split
  · rw [Adj,sub_sub_sub_cancel_left]
    exact h.symm
  rw [Adj,add_sub_add_right_eq_sub]
  exact h

def guardRow :=
  ((row d P.frameScale b).facing (decide (d = 1))).placed
    (P.mountAt d) (P.mountOne d) (P.mountEdge d)

def guardPlace (z : Site) := P.mountAt d (z+(0,P.K-1))

theorem guardOne : Function.Injective (P.guardPlace d) :=
  fun _ _ h => add_right_cancel (P.mountOne d h)

theorem guardEdge (x y : Site) (h : Adj x y) :
    Adj (P.guardPlace d x) (P.guardPlace d y) :=
  P.mountEdge d _ _ (by rw [Adj,add_sub_add_right_eq_sub]; exact h)

theorem guardLen : (P.guardRow d b).len = ((text d P.k).s : ℤ) :=
  (Route.readLen (row d P.frameScale b) _).trans
    (((line d).row_length b (!b) P.k).trans ((line d).size P.k).symm)

theorem guardRead (s : ℤ) :
    (P.guardRow d b).atTime s =
      P.guardPlace d (((line d).row b (Patch.side d b) P.k).atTime s) := by
  by_cases e : d = 1
  · subst d
    cases b <;> simp [guardRow,guardPlace,row,Patch.side,Strip.Line.row,
      Route.reverse,Route.shift,Route.placed,Route.facing]
    <;> rfl
  simp only [guardRow,guardPlace,row,Patch.side,e,decide_false,ite_false,
    Route.placed,Route.facing,Route.shift,Bool.false_eq_true]
  rfl

theorem guardCover {z : Site} (m : (P.guardRow d b).visits z) :
    ∃ u, (row d P.frameScale b).visits u ∧ P.mountAt d u = z := by
  rw [guardRow,Route.at_image] at m
  obtain ⟨u,h,g⟩ := m
  exact ⟨u,(Route.readSites ..).mp h,g⟩

end TriAPX.Patch.Dimensions
