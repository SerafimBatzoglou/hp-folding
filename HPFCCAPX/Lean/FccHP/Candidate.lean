module

public import FccHP.Lookup

/-! Use just the A and C requests of bit zero. The selection
depends only on the arrays and the returned coordinates. -/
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

def candidate (D : Family bits p g) (pos : 0 < bits) (points : ℕ → Site)
    (i : Inner g p) : Option (Side g p × Side g p) := do
  let z : Fin bits := ⟨0,pos⟩
  let ab ← D.lookup pos points i z (.A ((D.pair i).1 z))
  let bc ← D.lookup pos points i z (.C ((D.pair i).2 z))
  return (ab,bc)

theorem Book.candidate_paid (h : D.Book pos w borrow give)
    (paid : D.Paid pos f borrow give i l r) : D.candidate pos f.coord i = some (l,r) := by
  let z : Fin bits := ⟨0,pos⟩
  have left : (D.labels l).offers z (.A ((D.pair i).1 z)) := by
    simp [Outer.offers,paid.ab,left,paid.sameA]
  have right : (D.labels r).offers z (.C ((D.pair i).2 z)) := by
    simp [Outer.offers,paid.bc,right,paid.sameC]
  have ab := h.lookup_paid (i := i) (by rfl) left (paid.spentAB z _ left)
  have bc := h.lookup_paid (i := i) (by rfl) right (paid.spentBC z _ right)
  simp [candidate,ab,bc,z]

theorem Book.recovered (h : D.Book pos w borrow give)
    (ok : f.Compares bits pos (h.middle.ref i)) :
    ∃ l r, D.candidate pos f.coord i = some (l,r) ∧ D.Paid pos f borrow give i l r ∧
      h.Close f i l r := by
  obtain ⟨l,r,a,b⟩ := h.at_reference f ok
  exact ⟨l,r,h.candidate_paid a,a,b⟩

end Family
end FccHP.Seven
