module

public import SquareFold.PriorMemory

/-! Both ranks in a memory-dependent match are at least two.
They were smaller by one in the preceding column, preserving the
comparison at the same priority, with a double partner there. -/
@[expose] public section
namespace SquareFold.Prior
open Alignment

theorem linked_support (S T : Finset ℤ) (R U : ReadingZ) (a : Unique R) (b : Unique U)
    (u : Bool) {l r c t : CellZ} (i : (c,l) ∈ windows R) (j : (t,r) ∈ windows U)
    (p : Progress l c) (q : Progress r t) :
    Supports (lookupRule S T R U) (emit R.single U.single u l r)
      (emit R.single U.single u c t) := by
  intro m e n
  have i1 {z : ℤ} := needs_late (z := z) (S := S) (T := T) a b i j
  have i2 {z : ℤ} := needs_late (z := z) (S := T) (T := S) b a j i
  cases c with
  | plain x f =>
    cases t with
    | plain y g =>
      have z := no_insert S T R U u x y f g
      rw [emit] at e
      rw [e] at z
      exact (n.1.ne' z).elim
    | marked y v k =>
      rw [emit] at e
      cases e
      simp only [Needs,lookupRule,Bool.false_eq_true,↓reduceIte] at n
      have z := (i1 (z := v) rfl n.1 n.2).1
      exact (show ¬ (1:ℕ) < 0 by decide) z |>.elim
  | marked x w o =>
    cases t with
    | plain y g =>
      rw [emit] at e
      cases e
      simp only [Needs,lookupRule,Bool.false_eq_true,↓reduceIte] at n
      have z := (i2 (z := w) rfl n.1 n.2).1
      exact (show ¬ (1:ℕ) < 0 by decide) z |>.elim
    | marked y v k =>
      rw [emit] at e
      split at e
      · rename_i z
        cases e
        simp only [Needs,lookupRule,Bool.false_eq_true,↓reduceIte] at n
        obtain ⟨h,s⟩ := i1 (z := v) rfl n.1 n.2
        obtain ⟨g,f,t⟩ := prior_ranks (u := u) p q h z
        exact prior_offer (R := R) (U := U) (v := true) (u := u) g f ⟨t,s⟩
      rename_i z
      cases e
      simp only [Needs,lookupRule,Bool.false_eq_true,↓reduceIte] at n
      obtain ⟨h,s⟩ := i2 (z := w) rfl n.1 n.2
      obtain ⟨f,g,t⟩ := prior_ranks (u := !u) q p h ((supplies_flip u o k).mpr z)
      exact prior_offer (R := R) (U := U) (v := false) (u := u) g f ⟨(supplies_flip _ _ _).mp t,s⟩

end SquareFold.Prior
