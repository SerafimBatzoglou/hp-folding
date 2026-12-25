module

public import SquareHP.ColumnPlan

/-! Every internal vertex of a prescribed column has two actual
    nonconsecutive contacts. The starting ranks may vary by row. -/
@[expose] public section
namespace SquareHP.Rails.Size
namespace Program
variable {s : Size} (B : s.Program) (f : Fold B.schedule.tape.word) {E : Finset ℕ}
  {v : ℕ → ℕ → Site} {x : HPos B.schedule.tape.word}

theorem full_column (p : B.Places f E v) {lo hi : ℕ} (a : lo < B.lineNo x)
    (b : B.lineNo x < hi) (c : hi ≤ 20) (rank : ℕ → ℕ) (r : B.loc x = rank (B.lineNo x))
    (ok : ∀ t, lo ≤ t → t ≤ hi →
      rank t < s.width t ∧ (10 ≤ t → t ≤ 14 → rank t ∉ E))
    (step : ∀ t, lo ≤ t → t < hi → Adj (v t (rank t)) (v (t+1) (rank (t+1)))) : f.Full x := by
  let t := B.lineNo x
  have u := ok (t-1) (by unfold t; omega) (by unfold t; omega)
  have w := ok (t+1) (by unfold t; omega) b
  obtain ⟨y,i,_,ypos⟩ := B.placed_at f p (by unfold t; omega) u.1 u.2
  obtain ⟨z,j,_,zpos⟩ := B.placed_at f p (by unfold t; omega) w.1 w.2
  have xp : f.pos x.val = v t (rank t) := by
    rw [p x (by rw [r]; exact (ok _ a.le b.le).2),r]
  apply B.by_neighbors f x y z (by omega)
  · have e := step (t-1) (by unfold t; omega) (by unfold t; omega)
    rw [show t-1+1 = t by unfold t; omega] at e
    rwa [ypos,xp]
  rw [xp,zpos]
  exact step t a.le b

end Program

def guardRank (s : Size) (right : Bool) (a t : ℕ) := if right then s.width t-1-a else a

theorem guard_valid (s : Size) {a : ℕ} (h : a < s.guards/2) (r : Bool) (t : ℕ) :
    s.guardRank r a t < s.width t ∧ ¬s.InBody t (s.guardRank r a t) := by
  have := (s.bounds t).1
  unfold guardRank InBody
  split <;> omega

namespace Program
variable {s : Size} (B : s.Program) (f : Fold B.schedule.tape.word) {E : Finset ℕ}
  {v : ℕ → ℕ → Site} {x : HPos B.schedule.tape.word}

theorem full_guard (p : B.Places f E v) (g : s.Columns E v)
    (odd : B.lineNo x % 2 = 1) (guard : ¬s.InBody (B.lineNo x) (B.loc x)) : f.Full x := by
  have j := B.loc_bound x
  have line := B.line_range x
  obtain ⟨r,a,h,w⟩ : ∃ r a, a < s.guards/2 ∧ B.loc x = s.guardRank r a (B.lineNo x) := by
    by_cases h : B.loc x < s.guards/2
    · exact ⟨false,B.loc x,h,rfl⟩
    unfold InBody at guard
    refine ⟨true,s.width (B.lineNo x)-1-B.loc x,by omega,?_⟩
    simp only [guardRank,ite_true]
    omega
  apply B.full_column f p (lo := 0) (hi := 20) (by omega) (by omega) le_rfl
    (s.guardRank r a) w
  · intro t _ _
    refine ⟨(s.guard_valid h r t).1,?_⟩
    intro lo hi mem
    apply (s.guard_valid h r t).2
    unfold InBody
    rw [Plan.mobileBlock.width s t lo hi]
    exact g.inside _ mem
  intro t _ ht
  cases r
  · exact g.left a h t ht
  exact g.right a h t ht

end Program
end SquareHP.Rails.Size
