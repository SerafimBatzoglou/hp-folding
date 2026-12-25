module

public import CubicHP.FormulaSource
public import Mathlib.Data.List.Cycle

/-! Put each variable's occurrences in clause order. The cyclic
    permutation is computed by list operations, also on singletons. -/
@[expose] public section
namespace CubicHP.Clause

variable {l m : ℕ} (F : Formula l m)
def positions (v : Fin m) : List (Occ l) :=
  (List.ofFn (finProdFinEquiv (m := l) (n := 3)).symm).filter fun i => F.var i = v

theorem once (v : Fin m) : (positions F v).Nodup :=
  List.Nodup.filter _ (List.nodup_ofFn.mpr finProdFinEquiv.symm.injective)

theorem at_var {v : Fin m} {i : Occ l} : i ∈ positions F v ↔ F.var i = v := by
  have h : i ∈ List.ofFn (finProdFinEquiv (m := l) (n := 3)).symm :=
    List.mem_ofFn.mpr ⟨finProdFinEquiv i,Equiv.symm_apply_apply _ _⟩
  simp only [positions,List.mem_filter,h,true_and,decide_eq_true_eq]

def after (i : Occ l) := (positions F (F.var i)).next i ((at_var F).mpr rfl)
def before (i : Occ l) := (positions F (F.var i)).prev i ((at_var F).mpr rfl)

theorem after_eq {v : Fin m} {i : Occ l} (a : i ∈ positions F v) :
    after F i = (positions F v).next i a := by
  obtain rfl := (at_var F).mp a
  rfl

theorem before_eq {v : Fin m} {i : Occ l} (a : i ∈ positions F v) :
    before F i = (positions F v).prev i a := by
  obtain rfl := (at_var F).mp a
  rfl

def rotateAll : Equiv.Perm (Occ l) where
  toFun := after F
  invFun := before F
  left_inv i := by
    have h : i ∈ positions F (F.var i) := (at_var F).mpr rfl
    rw [after_eq F h,before_eq F (List.next_mem _ _ h), List.prev_next _ (once F _)]
  right_inv i := by
    have h : i ∈ positions F (F.var i) := (at_var F).mpr rfl
    rw [before_eq F h,after_eq F (List.prev_mem _ _ h), List.next_prev _ (once F _)]

end CubicHP.Clause
