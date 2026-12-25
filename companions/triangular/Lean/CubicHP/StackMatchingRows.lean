module

public import CubicHP.StackTokenBlocks

/-! Read a coordinate of the indexed matching system compiled from a signed formula. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Forms

open Amplify Clause Constraint
variable {U R : Type} {k : U → R} {x : U → Tape}
    {l m : U → ℕ} {F : ∀ u, Formula (l u) (m u)}

theorem alternative {i : ∀ u, Fin (l u * 3 * 2)}
    (a : Count k x (fun u => (i u).val)) :
    Count k x (fun u => (Edges.index (alts.symm (i u)).1).val) ∧
    Selects k x (fun u => (alts.symm (i u)).2) := by
  obtain ⟨r,c⟩ := Count.split_fixed (Numbering.fin 2) (n := fun u => l u * 3) (i := i) a
  refine ⟨r.congr ?_,c⟩
  intro u
  exact congrArg Fin.val (Edges.index.apply_symm_apply _).symm

theorem Ready.token (h : Ready k x F) {i : ∀ u, Fin (Clause.triples (l u))}
    (a : Count k x (fun u => (i u).val)) (d : Fin 3) :
    Count k x (fun u => (system (cycle (F u)) (i u) d).val) := by
  have n := h.len.mul (.const _ _ 3)
  let record := fun u (t : Fin (Clause.triples (l u))) => unary (system (cycle (F u)) t d).val
  apply Fast.sumIndex (l := fun u => l u * 3 * 2)
    (m := fun u => l u * 3 + l u * 3 * 2 * 2) (i := i) record (n.mul (.const _ _ 2)) a
  · intro V f j idx
    have g := h.pull (f := f) (Fast.refl _ (fun v => x (f v)))
    obtain ⟨b,c⟩ := alternative (l := fun v => l (f v)) (i := j) idx
    apply Fast.congr (g.choice (o := fun v => (alts.symm (j v)).1) b c d)
    intro v
    exact congrArg (fun t => unary (coord (F (f v)) t d).val) (left (j v)).symm
  · intro V f j idx
    let k' := fun v t => record (f v) (finSumFinEquiv (.inr t))
    apply Fast.sumIndex (i := j) k' (n.pull f) idx
    · intro W g t z
      have s := h.pull (f := f ∘ g) (Fast.refl _ (fun w => x (f (g w))))
      have q := z.congr (m := fun w => (Edges.index (Edges.index.symm (t w))).val)
        (fun w => congrArg Fin.val (Edges.index.apply_symm_apply _).symm)
      apply Fast.congr (s.special (o := fun w => Edges.index.symm (t w)) q d)
      intro w
      exact congrArg (fun a => unary (coord (F (f (g w))) a d).val) (middle (t w)).symm
    · intro W g t z
      have s := h.pull (f := f ∘ g) (Fast.refl _ (fun w => x (f (g w))))
      let b := fun w => (finProdFinEquiv.symm (t w)).1
      obtain ⟨r,u⟩ := Count.split_fixed (Numbering.fin 2)
        (n := fun w => l (f (g w)) * 3 * 2) (i := t) z
      obtain ⟨p,q⟩ := alternative (l := fun w => l (f (g w))) (i := b) r
      apply Fast.congr (s.spare (o := fun w => (alts.symm (b w)).1) p q u d)
      intro w
      exact congrArg (fun a => unary (coord (F (f (g w))) a d).val) (right (t w)).symm

end CubicHP.Machine.Stack.Forms
