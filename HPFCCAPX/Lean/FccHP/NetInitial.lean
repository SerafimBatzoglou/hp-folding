module

public import FccHP.NetSize

/-! Initial gate counts include an entire presence test for each slot in the candidate word. -/
@[expose] public section
namespace FccHP.Net
open Source Flat Series Layout Scan NPComplete.CookLevin
open Format (Data)
variable {D : Source.Device} {S X Y : Type} {C : Context S} {i j n l b k m d t r : ℕ}

variable {K R J N : S → ℕ} (idx : Cell D ≃ Fin d)
variable {i : ∀ s, Fin ((R s+R s+1)*d)}

theorem firstSize (p : Params C K R)
    (a : Num C 8 (fun s => ((address idx (R s)).symm (i s)).1.val)) :
    Num C 11 (fun s => (initForms idx (C.u s) (K s) (R s) (i s)).cost) := by
  let M := fun s => K s+1
  let x := fun s => ((address idx (R s)).symm (i s)).1
  have e := slotIndex (x := fun z : Index M => x z.1) (j := fun z => z.2)
    (p.lift M) (a.lift M) (index C M)
  have h := (p.k.add (const C 1)).sum (e.mul ((extraSize p.k).lift M))
  refine ((const C 1).add h).congr ?_
  intro s
  rw [initForms,Function.comp_apply,first_cost _ (p.bound s)]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  change flag (slot (C.u s) (R s) j = x s) * extra (K s) =
    if slot (C.u s) (R s) j = x s then extra (K s) else 0
  unfold flag
  split <;> simp

theorem prefixSize (p : Params C K R) (a : Num C 12 (fun s => (i s).val)) :
    Num C 15 (fun s => before (initForms idx (C.u s) (K s) (R s)) (i s)) := by
  let M := fun s => (R s+R s+1)*d
  have z := index C M
  have n := axis idx (R := fun z : Index M => R z.1) (j := fun z => z.2) z
  have v := firstSize idx (i := fun z => z.2) (p.lift M) (n.widen (by decide))
  have e := (p.rows d).sum ((z.lt (a.lift M)).mul v)
  refine e.congr ?_
  intro s
  simp [before,flag,Context.child]
end FccHP.Net
