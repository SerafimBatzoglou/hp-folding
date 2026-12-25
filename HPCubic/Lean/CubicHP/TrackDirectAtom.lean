module

public import CubicHP.TrackInstance

/-! Direct outgoing intervals have a physical H immediately before
the closing marker in pricing order. The short HHH case is excluded. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit
open Circle Run
noncomputable section

def Outgoing (x : ℕ) := x ∈ [6,7,8,17,18]

instance (x : ℕ) : Decidable (Outgoing x) := by unfold Outgoing; infer_instance

variable {w : Word} {i j : Bool} {a b q : ℕ}

theorem at_exit (e : Edge w i a b) (h : Outgoing (atom w a b)) :
    w[Retain.stamp w b-1]? = some Letter.H := by
  have test : ∀ (x y : Bool) (m : Fin 3),
      Outgoing (cross x.toNat (Run.encode m y).val) → y = true := by decide
  unfold atom at h
  split at h
  · split at h <;> exfalso <;> revert h <;> decide
  have u := test _ _ _ h
  have l := e.lt
  have r : b < 2 * minority w := e.bound
  rw [direct,decide_eq_true_eq,show b-1+1=b by omega] at u
  rw [← u,Nat.add_sub_cancel]
  exact Retain.isH (by omega)

theorem at_entry (e : Edge w i a b) (h : Outgoing (flip (atom w a b))) :
    w[Retain.stamp w a+1]? = some Letter.H := by
  have test : ∀ (x y : Bool) (m : Fin 3),
      Outgoing (flip (cross x.toNat (Run.encode m y).val)) → x = true := by decide
  unfold atom at h
  split at h
  · split at h <;> exfalso <;> revert h <;> decide
  have u := test _ _ _ h
  have l := e.lt
  have r : b < 2 * minority w := e.bound
  rw [direct,decide_eq_true_eq] at u
  rw [u]
  exact Retain.isH (by omega)

theorem outgoing_H (l : q < minority w-1)
    (h : Outgoing (Opt.entry (row w i j) q)) :
    w[orient w j (start w i j (q+1)-1)]? = some Letter.H := by
  rw [Opt.row_entry,ite_eq_left l] at h
  cases j
  · exact at_exit (row_edge l i) h
  let r := minority w-1-1-q
  have y : r < minority w-1 := by unfold r; omega
  have x : w[center w i r+1]? = some Letter.H := at_entry (row_edge y i) h
  have g : source w true (q+1) = r := by simp [source,r]; omega
  have := (original (show r < minority w by omega) i).1
  have := period_long w
  rw [start,g]
  simp only [orient,ite_true]
  rwa [show period w - (period w - center w i r - 1) = center w i r+1 by omega]

theorem outgoing_long (l : q < minority w-1)
    (h : Outgoing (Opt.entry (row w i j) q)) :
    start w i j q + 2 < start w i j (q+1) := by
  have m := spacing l i j
  by_contra! e
  have r := Opt.short_iff.mp ((short_gap l i j).mpr (le_antisymm e m))
  rcases r with x|x <;> rw [x] at h <;> exfalso <;> revert h <;> decide

end
end CubicHP.Ratio.Frontier.Interval.Edit
