module
public import TriAPX.DiskTimes

/-! Relate the catalog order to row numbers and within-row test
indices. Short rows use k = 0. -/
@[expose] public section
namespace TriAPX.Patch.Single
open Formula Dimensions
variable (A : Single)

theorem gateIndex (i : Fin A.P.N) :
    (A.gate i).2.val = 95*A.n+(A.P.N-1-i.val) := by
  change 95*A.n+(A.P.N-1-(A.F.numbering (A.F.numbering.symm i)).val) = _
  exact congrArg (fun j : Fin (Fintype.card A.F.ColumnId) => 95*A.n+(A.P.N-1-j.val))
    (A.F.numbering.apply_symm_apply i)

theorem rowIndex (a : RowId A.n) (k : Fin (A.book.program a).n) :
    ((A.book.program a).x k).2.val =
      95*(A.n-1-a.1.val)+(46-within a.2+k.val) ∧
    k.val < 49 ∧ (within a.2 = 0 ∨ k.val = 0) := by
  rcases a with ⟨i,_|⟨b,j⟩⟩
  · exact ⟨A.testSlot i k,k.isLt,Or.inl rfl⟩
  have h : k.val < 1 := k.isLt
  change 95*(A.n-1-i.val)+(45-(23*b.val+j.val)) =
    95*(A.n-1-i.val)+(46-(1+23*b.val+j.val)+k.val) ∧ _
  exact ⟨by omega,by omega,Or.inr (by omega)⟩

theorem rowBefore (a : RowId A.n) (k : Fin (A.book.program a).n) :
    ((A.book.program a).x k).2.val < 95*A.n := by
  have := A.rowIndex a k
  have := a.1.isLt
  omega

theorem stepNumber (a : RowId A.n) :
    (A.book.program a).t = 47*a.1.val+within a.2 := by
  rw [A.index]
  change 0+47*a.1.val+within a.2 = _
  rw [zero_add]

private theorem earlier {n i j u v k l : ℕ} (hi : i < n) (hj : j < n)
    (hu : u < 47) (hv : v < 47) (hk : k < 49) (hl : l < 49)
    (lv : v = 0 ∨ l = 0)
    (h : 95*(n-1-i)+(46-u+k) < 95*(n-1-j)+(46-v+l)) :
    47*j+v < 47*i+u ∨ (47*i+u = 47*j+v ∧ k < l) := by omega

theorem rowOrder (a b : RowId A.n) (i : Fin (A.book.program a).n) (j : Fin (A.book.program b).n)
    (h : ((A.book.program a).x i).2.val < ((A.book.program b).x j).2.val) :
    (A.book.program b).t < (A.book.program a).t ∨ (a = b ∧ i.val < j.val) := by
  obtain ⟨x,y,_⟩ := A.rowIndex a i
  obtain ⟨p,q,r⟩ := A.rowIndex b j
  rw [x,p] at h
  have t := earlier a.1.isLt b.1.isLt (within_range a.2) (within_range b.2) y q r h
  rw [←A.stepNumber,←A.stepNumber] at t
  rcases t with g|⟨e,f⟩
  · exact Or.inl g
  rw [A.index,A.index] at e
  exact Or.inr ⟨(rowNumber A.n).injective (Fin.ext e),f⟩

end TriAPX.Patch.Single
