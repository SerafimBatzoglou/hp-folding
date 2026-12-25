module
public import TriAPX.StripClear

/-! Connect the concrete programs in the spelling to the cell
requests for one assignment. Include the possible dummy row. -/
@[expose] public section
namespace TriAPX.Patch.Single
open Formula Dimensions
variable (A : Single) (a : Assignment A.v)

structure Assigned (B : A.P.Program A.C) where
  choice : B.r.Choice
  u : Fin B.n → Request A.n
  disk : ∀ i, A.testDisk (u i) = B.x i
  row : ∀ i, (A.lane (u i)).i = B.r.i
  cell : ∀ i, A.cellAt a (u i) = B.j i-100*choice.p
  complete : ∀ w, (A.lane w).i = B.r.i → ∃ i, u i = w

theorem sameRow {x y : RowId A.n} (e : (A.book.row x).i = (A.book.row y).i) : x = y :=
  (rowsAt A.n A.book.block).unique (Nat.succ.inj e)

def longAssignment (i : Fin A.n) : A.Assigned a (A.book.longRow i) where
  choice := {
    p := 2*(((A.F i).pick a).val : ℤ)
    low := by omega
    high := by change _ ≤ (4 : ℤ); omega }
  u k := (i,.inl ((A.book.atTest i).symm k))
  disk _ := rfl
  row _ := rfl
  cell _ := rfl
  complete w h := by
    have e := A.sameRow (x := requestRow w) (y := (i,none)) h
    rcases w with ⟨j,t|t⟩
    · have g : j = i := congrArg Prod.fst e
      subst j
      refine ⟨A.book.atTest i t,?_⟩
      change ((i,.inl ((A.book.atTest i).symm (A.book.atTest i t))) : Request A.n) = _
      rw [Equiv.symm_apply_apply]
    simp [requestRow] at e

def shortAssignment (i : Fin A.n) (t : Advance) :
    A.Assigned a (A.book.shortRow i t) where
  choice := ⟨0,le_rfl,le_rfl⟩
  u _ := (i,.inr t)
  disk _ := rfl
  row _ := rfl
  cell _ := rfl
  complete w h := by
    have e := A.sameRow (x := requestRow w) (y := (i,some t)) h
    rcases w with ⟨j,k|k⟩
    · simp [requestRow] at e
    simp only [requestRow,Prod.mk.injEq,Option.some.injEq] at e
    refine ⟨(0 : Fin 1),?_⟩
    rw [e.1,e.2]

def assigned (w : RowId A.n) : A.Assigned a (A.book.program w) := by
  rcases w with ⟨i,_|t⟩
  · exact A.longAssignment a i
  exact A.shortAssignment a i t

def dummyAssignment (t : Fin A.P.q) (h : ¬t.val < 47*A.n) :
    A.Assigned a (Program.dummy A.P A.C t) where
  choice := ⟨0,le_rfl,le_rfl⟩
  u k := Fin.elim0 k
  disk k := Fin.elim0 k
  row k := Fin.elim0 k
  cell k := Fin.elim0 k
  complete w e := by
    have z : (rowsAt A.n 0).number (requestRow w) = t.val := Nat.succ.inj e
    have := rowsAt_range 0 (requestRow w)
    omega

def assignment (t : Fin A.P.q) : A.Assigned a (A.rows t) := by
  unfold rows
  split
  · exact A.assigned a _
  exact A.dummyAssignment a t (by assumption)

end TriAPX.Patch.Single
