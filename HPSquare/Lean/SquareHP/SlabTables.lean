module

public import SquareHP.SingleRows

/-! Choose the actual timed tables for all three programs at once,
    retaining the same exceptional ranks as in the assignment. -/
@[expose] public section
namespace SquareHP.Rails.Instance.Assignment
open Draw
variable {A : Instance} (P : A.Assignment)

structure Cores (T : ℕ → Regions) (V : ℕ → Positions) : Prop where
  sections : ∀ l, Size.Program.Block l → ∀ r, r ≤ 4 →
    A.plan.program.Section (l+r) (V l r) (T l r)
  exclusive : ∀ l, Size.Program.Block l → ∀ r, r ≤ 4 → ∀ s, s ≤ 4 →
    ∀ p, T l r p → T l s p → r = s
  room : ∀ l, Size.Program.Block l → ∀ r, r ≤ 4 → ∀ p, T l r p → A.board.slab l r p
  adj : ∀ l, Size.Program.Block l → ∀ k, A.s.InBody l k → (l = 10 → k ∉ P.sacrificed) →
    ∀ r, r < 4 → Adj (V l r k) (V l (r+1) k)

theorem cores : ∃ T V, P.Cores T V := by
  obtain ⟨S,u,_⟩ := P.mounted_cores
  let T := fun l => A.board.across l (S l)
  have each (l) (h : Size.Program.Block l) : A.ThroughCore l (P.omissions l) (T l) :=
    (u l h).connect h
  have path (l) (h : Size.Program.Block l) := (each l h).read.2
  choose! V spec using path
  refine ⟨T,V,?_,fun l h => (spec l h).1.exclusive,fun l h => (each l h).room,?_⟩
  · intro l h r i
    obtain ⟨v,f,_⟩ := spec l h
    have e : A.s.rightLink (l+r) = A.plan.finish l+1 := A.plan.right_rank h i
    refine ⟨?_,(f r i).1,?_,fun p w => ⟨((each l h).room r i p w).1,
      ((each l h).room r i p w).2.1⟩⟩
    · change Reads _ _ _ (A.s.rightLink (l+r)) _
      rw [e,A.plan.tick_lane h i]
      exact v.lane r i
    change V l r (A.s.rightLink (l+r)) = _
    rw [e]
    exact (f r i).2
  intro l h k b safe
  obtain ⟨m,n⟩ := (A.plan.in_body_iff h k).mp b
  change A.s.guards/2 ≤ k at m
  have lo : A.s.baseLink+1 = A.s.guards/2 := (A.s.guard_ranks l).1
  apply (spec l h).2.2 k (by omega) (by omega)
  unfold omissions
  split
  · exact safe ‹_›
  simp

end SquareHP.Rails.Instance.Assignment
