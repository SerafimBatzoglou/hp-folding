module
public import TriAPX.TestSequence

/-! Compute both families of lengths. All clause and short rows
invert their global row number. Only the optional dummy is left. -/
@[expose] public section
namespace TriAPX
open Formula
def Formula.rowNumber (n : ℕ) : RowId n ≃ Fin (47*n) :=
  FiniteRank.number (fun a => ⟨(rowsAt n 0).number a,by
    simpa only [zero_add] using (rowsAt_range 0 a).2⟩)
    (fun _ _ e => (rowsAt n 0).unique (congrArg Fin.val e)) (row_count n)

namespace Patch.Dimensions
variable {v n : ℕ} {P : Dimensions} {F : Formula v n} {C : P.D.Catalog}

def Listing.program (B : P.Listing F C) (a : RowId n) : P.Program C :=
  match a.2 with
  | none => B.longRow a.1
  | some t => B.shortRow a.1 t

theorem Listing.time (B : P.Listing F C) (a : RowId n) :
    (B.program a).t = (rowsAt n B.block).number a := by
  rcases a with ⟨i,_|t⟩ <;> rfl

def Program.dummy (P : Dimensions) (C : P.D.Catalog) (t : Fin P.q) : P.Program C where
  r := ⟨t.val+1,⟨by omega,t.isLt⟩,0,Or.inl rfl⟩
  n := 0
  x := Fin.elim0
  j := Fin.elim0
  valid i := Fin.elim0 i
  order i := Fin.elim0 i

structure Table (P : Dimensions) (C : P.D.Catalog) where
  gates : Fin P.N → C.Id
  rows : Fin P.q → P.Program C
  timed : ∀ i, (rows i).t = i.val

namespace Table
variable (B : P.Table C)

def rail : P.Rail where
  gateLen i := if h : i < P.N then ((C.text (B.gates ⟨i,h⟩)).s : ℤ) else 2*P.port
  rowLen t := if h : t < P.q then (B.rows ⟨t,h⟩).len else 0
  gateMin i := by
    split
    · rename_i h
      exact sub_nonneg.mp (Lane.extraNonneg (P := P) (C := C) (B.gates ⟨i,h⟩))
    exact le_rfl
  rowMin t := by split; exact (Program.positive _).le; exact le_rfl

theorem gate (i : Fin P.N) : ((C.text (B.gates i)).s : ℤ) = B.rail.gateLen i := by
  simp only [rail,dite_eq_left i.isLt]

theorem row (t : Fin P.q) : B.rail.rowLen t = (B.rows t).len := by
  simp only [rail,dite_eq_left t.isLt]

end Table
end Patch.Dimensions

namespace Patch.Single
open Dimensions
variable (A : Single)

def rows (t : Fin A.P.q) :=
  if h : t.val < 47*A.n then A.book.program ((rowNumber A.n).symm ⟨t,h⟩)
  else Program.dummy A.P A.C t

theorem index (a : RowId A.n) : (A.book.program a).t = (rowNumber A.n a).val :=
  A.book.time a

def table : A.P.Table A.C where
  gates := A.gate
  rows := A.rows
  timed t := by
    unfold rows
    split
    · rw [A.index,Equiv.apply_symm_apply]
    rfl

def rail := A.table.rail

theorem gateLen (i : Fin A.P.N) : ((A.C.text (A.gate i)).s : ℤ) = A.rail.gateLen i :=
  A.table.gate i

theorem rowLen (a : RowId A.n) :
    A.rail.rowLen (A.book.program a).t = (A.book.program a).len := by
  let t : Fin A.P.q := ⟨_,(A.book.program a).time⟩
  have e : A.table.rows t = A.book.program a := by
    have lt : t.val < 47*A.n := (A.index a).le.trans_lt (rowNumber A.n a).isLt
    have z : (⟨t.val,lt⟩ : Fin (47*A.n)) = rowNumber A.n a := Fin.ext (A.index a)
    change A.rows t = _
    rw [rows,dite_eq_left lt,z,Equiv.symm_apply_apply]
  exact (A.table.row t).trans (congrArg Program.len e)

end Patch.Single
end TriAPX
