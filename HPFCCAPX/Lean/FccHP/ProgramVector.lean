module

public import FccHP.IndexedSide

/-! Gather a fixed finite table of computed unary values using the exact function numbering. -/
@[expose] public section
namespace FccHP.Program
open Port (endpoint Fast)
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k : S → ℕ} {N n m t : ℕ}

theorem collect {Y : Type} (v : Number X) (w : Number Y)
    (f : S → X → Y) (h : ∀ x, Code src w (fun s => f s x)) :
    Code src (v.arr w) f := by
  classical
  let e := v.arr w
  let : Fintype X := Fintype.ofEquiv _ v.id.symm
  have eq (g : X → Y) (u : Finset X) :
      Value src (fun s => flag (∀ x ∈ u, f s x = g x)) := by
    induction u using Finset.induction_on with
    | empty => simpa [flag] using constant src 1
    | @insert x u _ ih =>
      have z := h x
      unfold Code at z
      refine ((z.eq (constant src (w.id (g x)).val)).mul ih).congr ?_
      intro s
      by_cases p : f s x = g x <;> simp [flag,Fin.val_inj,p]
  have a (j : Fin e.size) :
      Value src (fun s => flag ((e.id (f s)).val = j.val) * j.val) := by
    refine ((eq (e.id.symm j) Finset.univ).mul (constant src j.val)).congr ?_
    intro s
    have b : (∀ x, f s x = e.id.symm j x) ↔ e.id (f s) = j := by
      rw [← funext_iff,Equiv.eq_symm_apply]
    simp only [flag,Finset.mem_univ,forall_const,b,Fin.val_inj]
  refine (Program.sum (fun j : Fin e.size => fun s =>
    flag ((e.id (f s)).val = j.val) * j.val) a).congr ?_
  intro s
  simp [flag,Fin.val_inj,e]

end FccHP.Program
