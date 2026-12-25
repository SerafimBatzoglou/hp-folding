module

public import FccHP.Candidate

/-! Every surviving comparison is the output of the very same
algorithm, at every admissible pair of analysis scales. -/
@[expose] public section
namespace FccHP.Seven
open Alphabet
variable {bits p g : ℕ}
variable {pos : 0 < bits} {w : Word} {o e d a b s : ℕ} {I : Type} {x y : Idx w}
variable {D : Family bits p g} {i j : Inner g p} {l r : Side g p}
  {z : Fin bits} {t : Test}
  {borrow : Inner g p → Tests w bits} {give : Side g p → Tests w bits}
variable {f : Fold w}
namespace Family

def Recovered (D : Family bits p g) (pos : 0 < bits) (h : D.Layout pos w)
    (f : Fold w) (B : Finset (Inner g p)) :=
  (∀ i, i ∉ B → ∃ l r, D.candidate pos f.coord i = some (l,r) ∧
      D.Match i l r ∧ h.Close f i l r) ∧
  ∀ i j, i ∉ B → j ∉ B → i ≠ j → ∀ l r l' r',
    D.candidate pos f.coord i = some (l,r) → D.candidate pos f.coord j = some (l',r') →
      l ≠ l' ∧ l ≠ r' ∧ r ≠ l' ∧ r ≠ r'

theorem Book.recovery (h : D.Book pos w borrow give) (B : Finset (Inner g p))
    (ok : ∀ i, i ∉ B → f.Compares bits pos (h.middle.ref i)) :
    D.Recovered pos h.toLayout f B := by
  constructor
  · intro i good
    obtain ⟨l,r,eq,a,b⟩ := h.recovered (ok i good)
    exact ⟨l,r,eq,a.matching,b⟩
  · intro i j hi hj ne l r l' r' ei ej
    obtain ⟨_,_,e,a,_⟩ := h.recovered (ok i hi)
    obtain ⟨_,_,e',a',_⟩ := h.recovered (ok j hj)
    rw [ei] at e
    rw [ej] at e'
    cases e
    cases e'
    exact h.disjoint f ne a a'

theorem recovery (D : Family bits p g) (pos : 0 < bits)
    (f : Fold (D.word pos)) (R T : ℕ)
    (big : 10^12*radius bits ≤ R) (align : 100*R ≤ T) :
    ∃ B : Finset (Inner g p), Loss bits g R T f B.card ∧
      D.Recovered pos (D.layout pos) f B := by
  obtain ⟨B,loss,ok⟩ := D.exceptions pos f R T big align
  obtain ⟨_,_,h⟩ := (D.layout pos).book
  exact ⟨B,loss,h.recovery B ok⟩

end Family
end FccHP.Seven
