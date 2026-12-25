module

public import SquareFold.PriorDiscount

/-! The ordinary transition bound still holds in the regrouped
alignment, and every restoration has room for the earlier site. -/
@[expose] public section
namespace SquareFold.Prior
open SquareHP Alignment SquareFold.Units

variable {w : Word} {A B : Finset (Idx w)} {d : Disjoint A B} {h : units B < units A}
  {k : ℕ} {u : Bool} {x y : Offer}

theorem free_entry (s : Sides A B) (i : x ∈ plan d h u k) (j : y ∈ plan d h u k)
    (v : Paired x y) :
    Entry (Sites.period w) x y ∧ (0 < rule d h y → 3 ≤ entryX (Sites.period w) x y) := by
  have p := entry_of_prices s i j (fun e a t b r => (plan_discount i j e a b r).2 t) v
  refine ⟨p,fun g => ?_⟩
  by_cases e : x.centerLeft = y.centerLeft
  · simp only [Entry,e,↓reduceIte] at p
    exact le_trans (by decide : (3:ℤ) ≤ 4) p.2.2.1
  obtain ⟨a,b,t⟩ := switch_center s i j e
  by_contra! m
  obtain ⟨f,c⟩ := t (by omega)
  exact g.ne' (plan_discount i j e (allowed d h _ g).1 c f).1

theorem free_circle (s : Sides A B) (d : Disjoint A B) (h : units B < units A) (u : Bool) (k : ℕ) :
    onCircle (fun x y => Entry (Sites.period w) x y ∧
      (0 < rule d h y → 3 ≤ entryX (Sites.period w) x y)) (plan d h u k) := by
  intro L r
  apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
  intro x y P Q g
  have i := r.mem_iff.mpr (show x ∈ L by rw [g]; simp)
  have j := r.mem_iff.mpr (show y ∈ L by rw [g]; simp)
  have v := List.isChain_iff_forall_rel_of_append_cons_cons.mp (paired_plan d h u k L r) g
  exact free_entry s i j v

end SquareFold.Prior
