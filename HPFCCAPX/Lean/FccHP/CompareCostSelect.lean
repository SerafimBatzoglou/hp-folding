module

public import FccHP.CompareCostProgram

/-! Rerun any one of a fixed finite family of tape producers specified by a computed address. -/
@[expose] public section
namespace FccHP.CompareCost
open Port (endpoint Fast)
open Program NPComplete.CookLevin Valuation Verifier Layout
open Format (Input)
open Column (reindex)
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {t : S → ℕ} {T : ℕ} {R : ℚ}

theorem write (p : Value src (fun s => (a s).length))
    (h : Column.Read src (fun s => (a s).length)
      (fun s j => Scan.cell (a s) j.val)) : Output src a := by
  let f := fun s (j : Fin (a s).length) => (a s).get j
  have d : Column.Read src (fun s => (a s).length) (fun s j => (f s j).toNat) := by
    refine Value.congr h ?_
    intro x
    simp only [Scan.cell,List.getElem?_eq_getElem x.2.isLt,Option.getD_some]
    rfl
  have g := Issue.singleton (b := fun x : Batch.Items (fun s => (a s).length) => f x.1 x.2) d
  refine (Batch.each p (fun s j => [f s j]) g).congr ?_
  intro s
  rw [Issue.joinBits]
  exact List.ofFn_get _

theorem select {e : Number X} {x : S → X} (p : Code src e x)
    (f : X → S → Data) (h : ∀ j, Output src (f j)) :
    Output src (fun s => f (x s) s) := by
  refine write (p.lookup (fun j s => (f j s).length) (fun j => (h j).length)) ?_
  let n := fun s => (f (x s) s).length
  obtain ⟨g,v⟩ := Batch.setup src n
  have u : Code (Batch.codes src n) e (fun y => x y.1) := reindex p _ g
  exact u.lookup (fun j y => Scan.cell (f j y.1) y.2.val)
    (fun j => GateTape.atBit (GateTape.post (h j) _ g) v)

end FccHP.CompareCost
