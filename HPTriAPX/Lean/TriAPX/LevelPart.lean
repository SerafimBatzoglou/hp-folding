module
public import TriAPX.ColumnRank

/-! Embed one formula's columns and rows at offsets in the common
frame. The partial inverse excludes columns belonging to other levels. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions
open Formula
variable {v n : ℕ}

structure Part (P : Dimensions) (F : Formula v n) where
  start : ℕ
  block : ℕ
  cols : start + Fintype.card F.ColumnId ≤ P.N
  rows : block + 47*n ≤ 47*P.n
  sorted : F.Sorted

namespace Part
variable {P : Dimensions} {F : Formula v n} (B : P.Part F)

def pos (x : F.ColumnId) : Fin P.N := ⟨B.start + (F.numbering x).val,by
  have := B.cols
  have := (F.numbering x).isLt
  omega⟩

def role (i : ℕ) : Option F.ColumnId :=
  if h : B.start ≤ i ∧ i < B.start + Fintype.card F.ColumnId then
    some (F.numbering.symm ⟨i-B.start,by omega⟩)
  else none

theorem reads (x : F.ColumnId) : B.role (B.pos x) = some x := by
  have a := (F.numbering x).isLt
  unfold role pos
  rw [dite_eq_left (by simp only; omega)]
  have e : (⟨B.start + (F.numbering x).val-B.start,by omega⟩ :
    Fin (Fintype.card F.ColumnId)) = F.numbering x := Fin.ext (by simp)
  simp only [e,Equiv.symm_apply_apply]

theorem inverse {i : ℕ} {x : F.ColumnId} (h : B.role i = some x) : (B.pos x).val = i := by
  unfold role at h
  split at h
  · obtain rfl := Option.some.inj h
    simp only [pos,Equiv.apply_symm_apply]
    omega
  contradiction

theorem triple (x : F.Core) : B.pos (x,0) < B.pos (x,1) ∧ B.pos (x,1) < B.pos (x,2) := by
  obtain ⟨l,r⟩ := F.adjacent x
  simp only [pos,Fin.lt_def]
  omega

theorem ordered {x y : F.Core} (h : F.key x < F.key y) (u t : Fin 3) :
    B.pos (x,u) < B.pos (y,t) :=
  Nat.add_lt_add_left (Fin.lt_def.mp (F.earlier h u t)) _

def row (a : RowId n) : P.Lane where
  i := (rowsAt n B.block).number a + 1
  valid := by have := rowsAt_range B.block a; have := B.rows; have := P.counts; omega
  budget := if a.2.isSome then 0 else 4
  allowed := by split <;> simp

theorem brief (i : Fin n) (t : Advance) : (B.row (i,some t)).budget = 0 := rfl

theorem long (i : Fin n) : (B.row (i,none)).budget = 4 := rfl

end Part
end TriAPX.Patch.Dimensions
