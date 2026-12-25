module
public import TriAPX.AnchorScan

/-! Read row sizes and disk indices directly from the global row
number. The possible padding row contains no disk and has zero budget. -/
@[expose] public section
namespace TriAPX.Program
open Patch Formula

def budgetAt (n t : ℕ) : ℤ := if t < 47*n then (if t%47 = 0 then 4 else 0) else 0
def testsAt (n t : ℕ) := if t < 47*n then (if t%47 = 0 then 49 else 1) else 0
def slotAt (n t j : ℕ) := 95*(n-1-t/47) + (if t%47 = 0 then 46+j else 46-t%47)

variable (A : Single)

theorem gateSlot (i : Fin A.P.N) :
    (A.gate i).2.val = 95*A.n+(A.P.N-1-i.val) := by
  change 95*A.n + (A.P.N-1-(A.F.numbering (A.F.numbering.symm i)).val) = _
  erw [Equiv.apply_symm_apply]

theorem checkSlot (i : Fin A.n) (a : Advance) (j : Fin 1) :
    (A.book.checks i a j).2.val = 95*(A.n-1-i.val)+(45-(23*a.1.val+a.2.val)) := by
  cases a
  rfl

theorem rowProfile (t : Fin A.P.q) :
    (A.rows t).r.budget = budgetAt A.n t.val ∧ (A.rows t).n = testsAt A.n t.val ∧
    ∀ j, ((A.rows t).x j).2.val = slotAt A.n t.val j.val := by
  let spec := fun B : A.P.Program A.C => B.r.budget = budgetAt A.n t.val ∧
    B.n = testsAt A.n t.val ∧ ∀ j, (B.x j).2.val = slotAt A.n t.val j.val
  change spec (A.rows t)
  unfold Single.rows
  by_cases h : t.val < 47*A.n
  · rw [dite_eq_left h]
    generalize e : (rowNumber A.n).symm ⟨t.val,h⟩ = a
    have k : (rowNumber A.n a).val = t.val := by rw [← e,Equiv.apply_symm_apply]
    change 0+47*a.1.val+within a.2 = t.val at k
    simp only [spec,budgetAt,testsAt,ite_eq_left h]
    rcases a with ⟨i,_|⟨b,m⟩⟩
    · change 0+47*i.val+0 = t.val at k
      have l : t.val%47 = 0 := by omega
      rw [ite_eq_left l,ite_eq_left l]
      refine ⟨rfl,rfl,?_⟩
      change ∀ j : Fin 49, (A.book.tests i j).2.val = slotAt A.n t.val j.val
      intro j
      rw [A.testSlot,slotAt,ite_eq_left l,show t.val/47 = i.val by omega]
    change 0+47*i.val+(1+23*b.val+m.val) = t.val at k
    have bnd : 1+23*b.val+m.val < 47 := by omega
    have rem : t.val%47 = 1+23*b.val+m.val := by
      rw [← k,zero_add,Nat.mul_add_mod,Nat.mod_eq_of_lt bnd]
    have l : t.val%47 ≠ 0 := by omega
    rw [ite_eq_right l,ite_eq_right l]
    refine ⟨rfl,rfl,?_⟩
    change ∀ j : Fin 1, (A.book.checks i (b,m) j).2.val = slotAt A.n t.val j.val
    intro j
    rw [checkSlot,slotAt,ite_eq_right l]
    dsimp only
    omega
  rw [dite_eq_right h]
  simp only [spec,budgetAt,testsAt,ite_eq_right h]
  exact ⟨rfl,rfl,fun j => Fin.elim0 j⟩

theorem laneIndex (t : Fin A.P.q) : (A.rows t).r.i = t.val+1 := by
  have g : (A.rows t).r.i - 1 = t.val := A.table.timed t
  have := (A.rows t).r.valid
  omega

end TriAPX.Program
