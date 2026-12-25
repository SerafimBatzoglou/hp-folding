module
public import TriAPX.FiniteRank

/-! An advancing group is inserted after its preceding variable.
Break ties by clause, then by group and test number. -/
@[expose] public section
namespace TriAPX
variable {v n : ℕ}

def Clause.atLit (c : Clause v) (j : Fin 3) := ![c.first,c.second,c.third] j

theorem Clause.var_mem (c : Clause v) (j : Fin 3) : (c.atLit j).index ∈ c.vars := by
  fin_cases j <;> simp [atLit,vars]

namespace Formula
variable (F : Formula v n)

def Sorted := ∀ i, (F i).first.index < (F i).second.index ∧
  (F i).second.index < (F i).third.index

def rootVar (i : Fin n) (j : Fin 3) : ↥F.live :=
  ⟨((F i).atLit j).index,F.active ((F i).var_mem j)⟩

def parent : F.Core → Fin v
  | .inl x => x.val
  | .inr (i,b,_) => (F.rootVar i b.castSucc).val

def offset : F.Core → ℕ
  | .inl _ => 0
  | .inr (i,b,j) => 46*i.val+23*b.val+j.val+1

def key (x : F.Core) := (F.parent x).val*(46*n+1) + F.offset x

theorem small (x : F.Core) : F.offset x < 46*n+1 := by
  rcases x with x|⟨i,b,j⟩ <;> simp only [offset] <;> omega

theorem blocks {x y : F.Core} (h : F.parent x < F.parent y) : F.key x < F.key y := by
  have t := Nat.mul_le_mul_right (46*n+1) (show (F.parent x).val+1 ≤ (F.parent y).val from h)
  rw [Nat.succ_mul] at t
  have := F.small x
  unfold key
  omega

theorem ties {x y : F.Core} (h : F.parent x = F.parent y) (a : F.offset x < F.offset y) :
    F.key x < F.key y := by
  unfold key
  rw [h]
  exact Nat.add_lt_add_left a _

theorem distinct : Function.Injective F.key := by
  intro x y eq
  have h : F.parent x = F.parent y := by
    rcases lt_trichotomy (F.parent x) (F.parent y) with l|e|r
    · exact ((F.blocks l).ne eq).elim
    · exact e
    exact ((F.blocks r).ne eq.symm).elim
  unfold key at eq
  rw [h] at eq
  have t := Nat.add_left_cancel eq
  clear eq
  rcases x with x|⟨i,b,j⟩ <;> rcases y with y|⟨k,c,l⟩ <;> simp only [offset] at t
  · exact congrArg Sum.inl (Subtype.ext h)
  · omega
  · omega
  have a : i = k := Fin.ext (by omega)
  have d : b = c := Fin.ext (by omega)
  have e : j = l := Fin.ext (by omega)
  rw [a,d,e]

end Formula
end TriAPX
