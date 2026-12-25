module

public import CubicHP.TrackLeadPattern

/-! Physical interpretation of a directed entrance in either row
orientation. These facts also hold away from the beginning of a move. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit
open Circle Run
noncomputable section

variable {w : Word} {i j : Bool} {q : ℕ}

theorem incoming_H (l : q < minority w-1)
    (h : Opt.entry (row w i j) q ∈ [4,5,15]) :
    w[orient w j (start w i j q+1)]? = some Letter.H := by
  rw [Opt.row_entry,ite_eq_left l] at h
  cases j
  · change label w i q ∈ [4,5,15] at h
    have e : Outgoing (flip (label w i q)) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with f|f|f <;> rw [f] <;> decide
    exact at_entry (row_edge l i) e
  let r := minority w-1-1-q
  have y : r < minority w-1 := by unfold r; omega
  have a : ∀ k : Fin 19, flip k.val ∈ [4,5,15] → Outgoing k.val := by decide
  have s : label w i r ≤ 18 := Opt.atom_small _ _ _
  have e : Outgoing (label w i r) := a ⟨label w i r,Nat.lt_succ_of_le s⟩ h
  have x : w[center w i (r+1)-1]? = some Letter.H := at_exit (row_edge y i) e
  have g : source w true q = r+1 := by simp [source,r]; omega
  have := (original (show r+1 < minority w by omega) i).1
  have := period_long w
  rw [start,g]
  simp only [orient,ite_true]
  rwa [show period w - (period w - center w i (r+1) + 1) = center w i (r+1)-1 by omega]

theorem incoming_long (l : q < minority w-1)
    (h : Opt.entry (row w i j) q ∈ [4,5,15]) :
    start w i j q + 2 < start w i j (q+1) := by
  have m := spacing l i j
  by_contra! e
  have r := Opt.short_iff.mp ((short_gap l i j).mpr (le_antisymm e m))
  rcases r with x|x <;> rw [x] at h <;> revert h <;> decide

end
end CubicHP.Ratio.Frontier.Interval.Edit
