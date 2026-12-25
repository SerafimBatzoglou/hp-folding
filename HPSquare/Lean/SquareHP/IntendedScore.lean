module

public import SquareHP.FullColumns

/-! A uniform score certificate for placements of the guards, both
    rails, and the mobile list outside the changed tokens. -/
@[expose] public section
namespace SquareHP.Rails.Size
variable {s : Size}

theorem odd_body {r a : ℕ} (t : r ≤ 20) (odd : r%2 = 1) (inside : s.InBody r a) :
    ∃ l, Program.Block l ∧ l < r ∧ r < l+4 ∧ s.InBody l a := by
  obtain ⟨l,h,b,c⟩ : ∃ l, Program.Block l ∧ l < r ∧ r < l+4 := by
    by_cases rail : 4 ≤ r ∧ r ≤ 8
    · exact ⟨4,Or.inl rfl,by omega,by omega⟩
    by_cases lower : 16 ≤ r ∧ r ≤ 20
    · exact ⟨16,Or.inr (Or.inr rfl),by omega,by omega⟩
    by_cases mob : 10 ≤ r ∧ r ≤ 14
    · exact ⟨10,Plan.mobileBlock,by omega,by omega⟩
    unfold InBody width guards at inside
    rw [ite_eq_right (not_or.mpr ⟨rail,lower⟩),ite_eq_right mob] at inside
    omega
  refine ⟨l,h,b,c,?_⟩
  unfold InBody at *
  rwa [h.width s r b.le c.le] at inside

namespace Program
variable (B : s.Program) (f : Fold B.schedule.tape.word) {E : Finset ℕ}
  {v : ℕ → ℕ → Site}

theorem column_score (p : B.Places f E v) (g : s.Columns E v) :
    s.ceiling ≤ f.score+4*E.card := by
  apply B.protected_score f
  intro x odd good
  by_cases h : s.InBody (B.lineNo x) (B.loc x)
  · obtain ⟨l,m,a,b,c⟩ := odd_body (B.line_range x) odd h
    have safe : l = 10 → B.loc x ∉ E := fun eq mem => good ⟨by omega,mem⟩
    apply B.full_column f p a b m.range (fun _ => B.loc x) rfl
    · intro t u w
      rw [m.width s t u w]
      unfold InBody at c
      refine ⟨by omega,?_⟩
      intro i j
      apply safe
      unfold Block at m
      omega
    exact g.body l m _ c safe
  exact B.full_guard f p g odd h

end Program
end SquareHP.Rails.Size

namespace SquareHP.Rails.Instance
variable {A : Instance}

namespace Assignment
variable (P : A.Assignment)

/-- Full geometric obligations for one assignment. A table specifies the
    H sites. The actual walk has to agree there except inside discarded
    token windows on the five mobile rows. -/
def Realizes (f : Fold A.word) : Prop :=
  ∃ v, A.s.Columns P.sacrificed v ∧ A.plan.program.Places f P.sacrificed v

theorem score {f : Fold A.word} (p : P.Realizes f) :
    A.s.ceiling ≤ f.score+1752*P.wrong.card := by
  obtain ⟨v,h,g⟩ := p
  have u : A.s.ceiling ≤ f.score+4*P.sacrificed.card :=
    A.plan.program.column_score f g h
  rw [P.risk_count] at u
  omega

end Assignment

theorem drawing_bound {M : Finset ℕ} (m : A.Feasible M)
    (draw : ∀ P : A.Assignment, ∃ f, P.Realizes f) :
    ∃ f : Fold A.word, A.s.ceiling ≤ f.score+5256*(A.s.q-M.card) := by
  obtain ⟨P,_,bad⟩ := A.assign m
  obtain ⟨f,h⟩ := draw P
  have e := P.score h
  exact ⟨f,by omega⟩

end SquareHP.Rails.Instance
