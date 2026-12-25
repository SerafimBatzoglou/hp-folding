module

public import CubicHP.TrackOriginal

/-! A direct first H, including both a short HHH interval and
a long crossing direct at both ends. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit
open Circle Run Opt
noncomputable section

def Immediate (x : ℕ) := x ∈ [1,4,5,8,15,18]
instance (x : ℕ) : Decidable (Immediate x) := by unfold Immediate; infer_instance

variable {w : Word} {i j : Bool} {a b q : ℕ}

theorem entry_adjacent (e : Edge w i a b) (h : Immediate (atom w a b)) :
    w[Retain.stamp w a+1]? = some Letter.H := by
  have test : ∀ (x y : Bool) (m : Fin 3),
      Immediate (cross x.toNat (Run.encode m y).val) → x = true := by decide
  unfold atom at h
  split at h
  · split at h <;> exfalso <;> revert h <;> decide
  have u := test _ _ _ h
  have l := e.lt
  have r : b < 2 * minority w := e.bound
  rw [direct,decide_eq_true_eq] at u
  rw [u]
  exact Retain.isH (by omega)

theorem exit_adjacent (e : Edge w i a b) (h : Immediate (flip (atom w a b))) :
    w[Retain.stamp w b-1]? = some Letter.H := by
  have test : ∀ (x y : Bool) (m : Fin 3),
      Immediate (flip (cross x.toNat (Run.encode m y).val)) → y = true := by decide
  unfold atom at h
  split at h
  · split at h <;> exfalso <;> revert h <;> decide
  have u := test _ _ _ h
  have l := e.lt
  have r : b < 2 * minority w := e.bound
  rw [direct,decide_eq_true_eq,show b-1+1=b by omega] at u
  rw [← u,Nat.add_sub_cancel]
  exact Retain.isH (by omega)

theorem immediate_H (l : q < minority w-1) (v : Immediate (entry (row w i j) q)) :
    w[orient w j (start w i j q+1)]? = some Letter.H := by
  rw [row_entry,ite_eq_left l] at v
  cases j
  · exact entry_adjacent (row_edge l i) v
  let r := minority w-1-1-q
  have y : r < minority w-1 := by unfold r; omega
  have e : w[center w i (r+1)-1]? = some Letter.H := exit_adjacent (row_edge y i) v
  have g : source w true q = r+1 := by simp [source,r]; omega
  have := (original (show r+1 < minority w by omega) i).1
  have := period_long w
  rw [start,g]
  simp only [orient,ite_true]
  rwa [show period w - (period w - center w i (r+1) + 1) = center w i (r+1)-1 by omega]

theorem Job.Compact.next_H {d : Job} (s : d.Compact) (h : d.Core) (l : q < d.op.width)
    (v : Immediate (entry d.stock (d.base+q))) : d.localBoard.H (d.elapsed q+1) := by
  have u := h.elapsed_lt l le_rfl
  rw [h.known.hydro _ (by rw [s.duration h]; omega),← Nat.add_assoc,h.elapsed_tick l.le]
  have := h.known.limit
  exact immediate_H (show d.base+q < minority d.w-1 by omega) v

end
end CubicHP.Ratio.Frontier.Interval.Edit
