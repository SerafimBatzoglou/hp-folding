module

public import SquareHP.TimedPieces

/-! Every H, including every mobile exception, is read on the
    literal word at its physical table position in either direction. -/
@[expose] public section
namespace SquareHP.Rails.Size.Program
open Draw
variable {s : Size} {B : s.Program} {v : Positions} {T : Regions}
  (r : B.Rows v T) {t : ℕ}

theorem at_arm (x : HPos B.schedule.tape.word) (e : (B.arm x).val = t) :
    B.loc x ≤ s.width (row t)-1 ∧
    (if t < 11 then x.val.val-B.schedule.firstTime t else B.schedule.lastTime t-x.val.val) =
      B.ticks (row t) (B.loc x) := by
  subst t
  exact ⟨Nat.le_sub_one_of_lt (B.loc_bound x),B.tick_word x⟩

include r in
theorem Rows.arm_timed (h : t < 21) :
    ∃ f, Timed f (B.schedule.firstTime t) (B.schedule.lastTime t)
        (B.armIn t) (B.armOut t) (T (row t)) ∧
      ∀ x : HPos B.schedule.tape.word, (B.arm x).val = t →
        f x.val.val = v (B.lineNo x) (B.loc x) := by
  have m := Nat.le_of_lt_succ (row_range h).1
  have d := r.ends (row t) m
  obtain ⟨g,path,pos⟩ := (r.trace _ m).timed (B.ticks_zero _) d.1 d.2
  have l := B.schedule.endpoints t
  have u := B.ticks_span h
  by_cases j : t < 11
  · rw [armIn,armOut,ite_eq_left j,ite_eq_left j]
    refine ⟨_,path.shift l u,?_⟩
    intro x e
    obtain ⟨a,b⟩ := at_arm x e
    rw [ite_eq_left j] at b
    rw [b,pos _ a,lineNo,e]
  rw [armIn,armOut,ite_eq_right j,ite_eq_right j]
  refine ⟨_,path.mirror l u,?_⟩
  intro x e
  obtain ⟨a,b⟩ := at_arm x e
  rw [ite_eq_right j] at b
  rw [b,pos _ a,lineNo,e]

end SquareHP.Rails.Size.Program
