module
public import TriAPX.DiskNumber

/-! Exact size choices for a single level. The catalog is fixed by the
formula and the chosen period before any route or disk time is given. -/
@[expose] public section
namespace TriAPX.Patch
open Formula

structure Single where
  v : ℕ
  n : ℕ
  F : Formula v n
  live : 1 ≤ n
  sorted : F.Sorted
  period : ℕ
  pos : 0 < period
  palette : DiskPalette

namespace Single
variable (A : Single)

def D : DiskLabels := ⟨Code.palette,1,A.period,A.pos,A.palette⟩
def P : Dimensions :=
  ⟨A.n,Fintype.card A.F.ColumnId,A.D,A.live,A.F.columns,le_rfl⟩
def part : A.P.Part A.F :=
  ⟨0,0,by rw [zero_add]; exact le_rfl,by rw [zero_add]; exact le_rfl,A.sorted⟩
def C := A.P.catalog (fun _ => Fintype.card A.F.DiskId)
  (fun _ i => decide (95*A.n ≤ i.val))
def level : Fin A.P.D.levels := ⟨0,by exact Nat.zero_lt_one⟩
def book := A.part.listing A.C A.level rfl

def gate (i : Fin A.P.N) : A.C.Id := A.book.idOf (.inl (A.F.numbering.symm i))

def variableIndex (j : Fin A.v) : Fin A.P.N :=
  if h : j ∈ A.F.live then A.book.pos (.inl ⟨j,h⟩,1)
  else A.book.pos (.inl (A.F.rootVar ⟨0,A.live⟩ 0),1)

theorem allocated (a : A.F.ColumnId) : A.gate (A.book.pos a) = A.book.idOf (.inl a) := by
  have eq : A.book.pos a = A.F.numbering a := Fin.ext (Nat.zero_add _)
  unfold gate
  have h := A.F.numbering.symm_apply_apply a
  exact congrArg (fun b => A.book.idOf (.inl b))
    ((congrArg A.F.numbering.symm eq).trans h)

theorem located (j : ↥A.F.live) :
    A.variableIndex j.val = A.book.pos (.inl j,1) := by
  rw [variableIndex,dite_eq_left j.property]

theorem count : ∑ h, A.C.count h = A.P.N+95*A.P.n := by
  change (∑ _ : Fin 1, Fintype.card A.F.DiskId) = Fintype.card A.F.ColumnId+95*A.n
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,one_smul] using
    (show Fintype.card A.F.DiskId = Fintype.card A.F.ColumnId+95*A.n from A.F.disk_count)

theorem large (i : Fin A.P.N) : A.C.radius (A.gate i).1 (A.gate i).2 = A.P.M := by
  have t : 95*A.n ≤ A.part.ordinal (.inl (A.F.numbering.symm i)) := Nat.le_add_right _ _
  change (if decide (95*A.n ≤ A.part.ordinal (.inl (A.F.numbering.symm i))) then A.P.M else A.P.m) = _
  simp only [decide_eq_true t,ite_true]

theorem small (i : Fin A.n) (t : Test ⊕ Advance) :
    let x := A.book.idOf (.inr (i,t))
    A.C.radius x.1 x.2 = A.P.m := by
  change (if decide (95*A.n ≤ A.part.ordinal (.inr (i,t))) then A.P.M else A.P.m) = _
  simp only [decide_eq_false (not_le.mpr (A.part.testsFirst i t)),Bool.false_eq_true,ite_false]

end Single
end TriAPX.Patch
