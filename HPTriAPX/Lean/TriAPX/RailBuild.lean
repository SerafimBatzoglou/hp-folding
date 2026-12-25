module
public import TriAPX.InventoryTime

/-! Construct the entire rail, including the total functions' values
outside physical rows. This discharges patch and anchor generation. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack Patch Finset
variable {U V R : Type} {k : U → R} {x : U → Tape} {n i : U → ℕ}

theorem Signed.lookup {d : U → ℤ} (s : Count k x n) (a : Count k x i)
    (b : U → ℕ → ℤ) (extra : Signed k x d)
    (outside : ∀ u, n u ≤ i u → b u (i u) = d u)
    (item : ∀ (W : Type) (f : W → U) (z : W → Tape) (j : ∀ w, Fin (n (f w))),
      Fast (fun w => k (f w)) z (fun w => x (f w)) →
      Count (fun w => k (f w)) z (fun w => (j w).val) →
      Signed (fun w => k (f w)) z (fun w => b (f w) (j w).val)) :
    Signed k x (fun u => b u (i u)) := by
  have v := Signed.sum s (fun u j => if j.val = i u then b u j.val else 0)
    (fun W f z j src idx => (Check.eq idx (Pins.count_from a src)).branch
      (item W f z j src idx) (.const _ _ 0))
  apply ((Check.lt a s).branch v extra).congr
  intro u
  split
  · rename_i p
    rw [sum_eq_single (⟨i u,p⟩ : Fin (n u))]
    · exact ite_eq_left rfl
    · exact fun j _ ne => ite_eq_right (fun t => ne (Fin.ext t))
    simp
  exact (outside u (by omega)).symm

theorem Inventory.rail {A : U → Single} (h : Inventory k x A) :
    RailTime k x (fun u => (A u).rail) := by
  refine ⟨h.sizes,?_,?_⟩
  · intro W f z j src idx
    have g := h.pull src
    apply Signed.lookup g.sizes.columns idx (fun w => (A (f w)).rail.gateLen)
      ((Signed.const _ _ 2).mul g.sizes.port)
    · intro w p
      exact dite_eq_right (not_lt.mpr p)
    intro V l y i t c
    exact (g.pull t).gate (j := i) c
  intro W f z j src idx
  have g := h.pull src
  apply Signed.lookup g.sizes.lanes idx (fun w => (A (f w)).rail.rowLen) (.const _ _ 0)
  · intro w p
    exact dite_eq_right (not_lt.mpr p)
  intro V l y i t c
  exact (g.pull t).row (t := i) c

theorem decisionInventory : Inventory (fun _ => ()) Decision.Input.tape single :=
  ⟨decisionSizes,decisionCatalog⟩

theorem decisionRail :
    RailTime (fun _ => ()) Decision.Input.tape (fun u => (single u).rail) :=
  decisionInventory.rail

theorem decisionPatch :
    Scan (fun _ => ()) Decision.Input.tape (fun u => (single u).rail.J.M.table) :=
  (decisionSizes.rowsAt decisionRail.finish.pos).scan

theorem decisionAnchors :
    Scan (fun _ => ()) Decision.Input.tape (fun u => (single u).rail.J.text) :=
  decisionRail.anchors

end TriAPX.Program
