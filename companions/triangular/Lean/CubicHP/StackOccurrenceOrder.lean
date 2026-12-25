module

public import CubicHP.StackBoundedFamily

/-! The matching cycle and the expander enumeration list the same occurrences in the same order. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Forms

open Clause Expansion
variable {l m : ℕ} (F : Formula l m) (v : Fin m)

theorem ordered : positions F v = List.ofFn (point F v) := by
  let r := fun a b : Occ l => (Edges.index a).val < (Edges.index b).val
  let : Std.Antisymm r := ⟨fun _ _ h t => False.elim (Nat.lt_asymm h t)⟩
  let : Std.Irrefl r := ⟨fun _ => Nat.lt_irrefl _⟩
  apply List.Pairwise.eq_of_mem_iff (r := r)
  · apply List.Pairwise.filter
    apply List.pairwise_ofFn.mpr
    intro i j lt
    change (Edges.index (Edges.index.symm i)).val < (Edges.index (Edges.index.symm j)).val
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    exact lt
  · exact List.pairwise_ofFn.mpr fun i j lt => (Positions.before F v i j).mpr lt
  · intro a
    rw [at_var,List.mem_ofFn]
    exact ⟨Expansion.covered F a,fun ⟨i,h⟩ => h ▸ owner F v i⟩

def advance {n : ℕ} (i : Fin n) : Fin n := ⟨(i.val+1)%n,Nat.mod_lt _ i.pos⟩

theorem successor (i : Fin (fiber F v).card) :
    (cycle F).next (point F v i) = point F v (advance i) := by
  have h := rotate_get F v i.val (by rw [ordered,List.length_ofFn]; exact i.isLt) 1
  simp only [ordered,List.length_ofFn,List.getElem_ofFn,Function.iterate_one] at h
  exact h

theorem cyclic (o : Occ l) (e : F.var o = v) (i : Fin (fiber F v).card)
    (h : Positions.rank F v o = i.val) :
    (cycle F).next o = point F v (advance i) := by
  rw [(Positions.unique F v o i).mpr ⟨e,h⟩,successor]

end CubicHP.Machine.Stack.Forms
