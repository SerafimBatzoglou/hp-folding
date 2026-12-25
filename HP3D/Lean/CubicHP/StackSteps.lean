module

public import CubicHP.StackLabels

/-! Every terminating program trace costs exactly one TM2 step per control transfer. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open Turing
open NPComplete.CookLevin.TM2to1 (StepsTo stepsTo_cons stepsTo_trans stepsTo_zero)
open scoped Classical
noncomputable section

variable (L : Finset Path)

theorem child {k : Port} {again : Option Bool → Bool} {body : Option Bool → Code}
    {r : Path} (h : labels (.read k again body) r ⊆ L) (a : Option Bool) :
    labels (body a) (after k again body a r) ⊆ L := by
  intro l hl
  apply h
  rw [labels]
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,hl⟩)

theorem simulate {p : Code} {s v : Store} {n : ℕ} (run : Run p s v n)
    (r : Path) (h : labels p r ⊆ L) :
    StepsTo (TM2.step (code L)) (cfg L (p :: r) s) (cfg L r v) n := by
  induction run generalizing r with
  | skip s =>
    refine stepsTo_cons _ ?_ (stepsTo_zero _ _)
    simp only [cfg,TM2.step,code,at_entry L _ _ h]
    rfl
  | put k b s =>
    refine stepsTo_cons _ ?_ (stepsTo_zero _ _)
    simp only [cfg,TM2.step,code,at_entry L _ _ h]
    rfl
  | @seq p q s u v i j _ _ a b =>
    have hh : labels p (q::r) ∪ labels q r ⊆ L := by
      intro l hl
      apply h
      rw [labels]
      exact Finset.mem_insert_of_mem hl
    rw [Nat.add_comm i j]
    refine stepsTo_cons _ ?_ (stepsTo_trans _
      (a (q::r) (Finset.subset_union_left.trans hh)) (b r (Finset.subset_union_right.trans hh)))
    simp only [cfg,TM2.step,code,at_entry L _ _ h]
    rfl
  | exit a hs ha _ ih =>
    have f := child L h a
    have e := branch L _ _ _ _ _ h hs
    simp only [after,ha,Bool.false_eq_true,ite_false] at f e
    exact stepsTo_cons _ e (ih r f)
  | @«repeat» k again body s u v i j a hs ha _ _ ih ir =>
    have f := child L h a
    have e := branch L _ _ _ _ _ h hs
    simp only [after,ha,ite_true] at f e
    rw [Nat.add_comm i j]
    exact stepsTo_cons _ e (stepsTo_trans _ (ih _ f) (ir r h))

end

end CubicHP.Machine.Stack
