module
public import TriAPX.ColumnKey

/-! Each ranked core has three consecutive supply positions. The
literal and advancing columns have the required order within a clause. -/
@[expose] public section
namespace TriAPX.Formula
variable {v n : ℕ} (F : Formula v n)

def coreNumber := FiniteRank.enumeration F.key F.distinct

def number (x : F.ColumnId) : Fin (Fintype.card F.ColumnId) :=
  ⟨3*(F.coreNumber x.1).val + x.2.val,by
    have e : Fintype.card F.ColumnId = Fintype.card F.Core * 3 := by
      rw [Fintype.card_prod,Fintype.card_fin]
    have := (F.coreNumber x.1).isLt
    omega⟩

theorem number_unique : Function.Injective F.number := by
  rintro ⟨x,i⟩ ⟨y,j⟩ h
  have e : 3*(F.coreNumber x).val+i.val = 3*(F.coreNumber y).val+j.val := congrArg Fin.val h
  have a : F.coreNumber x = F.coreNumber y := Fin.ext (by omega)
  have b : i = j := Fin.ext (by omega)
  exact Prod.ext (F.coreNumber.injective a) b

def numbering := FiniteRank.number F.number F.number_unique rfl

theorem adjacent (x : F.Core) : (F.numbering (x,0)).val+1 = (F.numbering (x,1)).val ∧
    (F.numbering (x,1)).val+1 = (F.numbering (x,2)).val :=
  ⟨rfl,rfl⟩

theorem advance_after (i : Fin n) (b : Fin 2) (j : Fin 23) :
    F.key (.inl (F.rootVar i b.castSucc)) < F.key (.inr (i,b,j)) := by
  exact F.ties rfl (by simp only [offset]; omega)

theorem advance_before (h : F.Sorted) (i : Fin n) (b : Fin 2) (j : Fin 23) :
    F.key (.inr (i,b,j)) < F.key (.inl (F.rootVar i b.succ)) := by
  apply F.blocks
  fin_cases b
  · exact (h i).1
  exact (h i).2

theorem advance_order (i : Fin n) (b : Fin 2) {j l : Fin 23} (h : j < l) :
    F.key (.inr (i,b,j)) < F.key (.inr (i,b,l)) :=
  F.ties rfl (by simp only [offset]; omega)

theorem earlier {x y : F.Core} (h : F.key x < F.key y) (u v : Fin 3) :
    F.numbering (x,u) < F.numbering (y,v) := by
  have t : F.coreNumber x < F.coreNumber y := FiniteRank.lt F.key h
  change 3*(F.coreNumber x).val+u.val < 3*(F.coreNumber y).val+v.val
  omega

end TriAPX.Formula
