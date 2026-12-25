module

public import CubicHP.StackFinite

/-! Mixed radix addresses with varying block counts and a fixed or varying suffix. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open Amplify
variable {U R A : Type} {k : U → R} {x : U → Tape}

variable {n m : U → ℕ}

theorem Count.split_pair {i : ∀ u, Fin (n u * m u)}
    (t : Count k x (fun u => (i u).val)) (b : Count k x m) :
    Count k x (fun u => (finProdFinEquiv.symm (i u)).1.val) ∧
    Count k x (fun u => (finProdFinEquiv.symm (i u)).2.val) := by
  have p : ∀ u, 0 < m u := fun u => (finProdFinEquiv.symm (i u)).2.pos
  exact ⟨t.div b p,t.modulo b p⟩

theorem Count.make_pair {i : ∀ u, Fin (n u)} {j : ∀ u, Fin (m u)}
    (a : Count k x (fun u => (i u).val)) (b : Count k x (fun u => (j u).val))
    (w : Count k x m) :
    Count k x (fun u => (finProdFinEquiv (i u,j u)).val) :=
  b.add (w.mul a)

theorem Count.split_fixed (r : Numbering A) {i : ∀ u, Fin (n u * r.n)}
    (t : Count k x (fun u => (i u).val)) :
    Count k x (fun u => (finProdFinEquiv.symm (i u)).1.val) ∧
    Selects k x (fun u => r.idx.symm (finProdFinEquiv.symm (i u)).2) := by
  obtain ⟨a,b⟩ := Count.split_pair (i := i) t (.const k x _)
  refine ⟨a,Selects.of_count r ?_⟩
  simpa only [Equiv.apply_symm_apply] using b

end CubicHP.Machine.Stack
