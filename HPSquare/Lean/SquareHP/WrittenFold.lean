module

public import SquareHP.TapeInduction

/-! Restriction to the index type of the original binary word.
    No endpoint normalization or auxiliary sites are required. -/
@[expose] public section
namespace SquareHP.Rails.Size.Program
open Draw
variable {s : Size} {B : s.Program} {v : Positions} {T : Regions}
  {f : ℕ → Site} (h : B.Written v T 21 f)

namespace Written

theorem limit (x : Idx B.schedule.tape.word) : x.val ≤ B.schedule.firstTime 21 := by
  exact Nat.le_of_lt_succ (x.isLt.trans_le B.schedule.end_time.ge)

include h

def fold : Fold B.schedule.tape.word where
  pos x := f x.val
  unique := by
    intro x y e
    change f x.val = f y.val at e
    rcases lt_trichotomy x.val y.val with l|l|l
    · exact (h.path.unique _ _ (Nat.zero_le _) l (limit y) e).elim
    · exact Fin.ext l
    exact (h.path.unique _ _ (Nat.zero_le _) l (limit x) e.symm).elim
  step := by
    intro x y e
    rw [← e]
    exact h.path.step _ (Nat.zero_le _) (e.le.trans (limit y))

theorem placed (x : HPos B.schedule.tape.word) :
    h.fold.pos x.val = v (B.lineNo x) (B.loc x) := (h.marks x (B.arm x).isLt).2

end Written

theorem Rows.place (r : B.Rows v T) :
    ∃ g : Fold B.schedule.tape.word, ∀ x : HPos B.schedule.tape.word,
      g.pos x.val = v (B.lineNo x) (B.loc x) := by
  obtain ⟨_,u⟩ := r.write_all (le_refl 21)
  exact ⟨u.fold,u.placed⟩

end SquareHP.Rails.Size.Program
