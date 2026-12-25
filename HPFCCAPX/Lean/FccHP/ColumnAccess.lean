module

public import FccHP.ColumnGraph

/-! Evaluate an indexed column on a computed row and a computed underlying instance, with arbitrary reindexing. -/
@[expose] public section
namespace FccHP.Column
open Port (endpoint Fast)
open Program GraphTape NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {n v N : S → ℕ} {d t : ℕ}

variable {f : ∀ s, Fin (n s) → ℕ} {r : X → Data}

theorem Read.atRow (p : Read src n f) (g : X → S) (u : Output r (fun x => src (g x)))
    (j : ∀ x, Fin (n (g x))) (v : Value r (fun x => (j x).val)) :
    Value r (fun x => f (g x) (j x)) := by
  obtain ⟨w,h,e⟩ := p
  exact ((v.word.append u).apply h).congr fun x => e ⟨g x,j x⟩

def Family (src : S → Data) {I : S → Type} (e : ∀ s, Number (I s))
    (b : ∀ s, I s → ℕ) :=
  Read src (fun s => (e s).size) (fun s j => b s ((e s).id.symm j))

variable {I : S → Type} {e : ∀ s, Number (I s)} {b : ∀ s, I s → ℕ}

theorem Family.atRow (p : Family src e b) (g : X → S) (u : Output r (fun x => src (g x)))
    (j : ∀ x, I (g x)) (v : Program.Index r (fun x => e (g x)) j) :
    Value r (fun x => b (g x) (j x)) := by
  unfold Family at p
  exact (p.atRow g u (fun x => (e (g x)).id (j x)) v).congr fun x =>
    congrArg _ ((e (g x)).id.symm_apply_apply (j x))

theorem family (e : ∀ s, Number (I s)) (b : ∀ s, I s → ℕ)
    (v : ∀ {X : Type} {r : X → Data} (g : X → S), Output r (fun x => src (g x)) →
      ∀ j, Program.Index r (fun x => e (g x)) j → Value r (fun x => b (g x) (j x))) :
    Family src e b := by
  let n := fun s => (e s).size
  obtain ⟨u,p⟩ := Batch.setup src n
  refine v (fun x : Batch.Items n => x.1) u (fun x => (e x.1).id.symm x.2) ?_
  exact p.congr fun x => congrArg Fin.val ((e x.1).id.apply_symm_apply x.2).symm

end FccHP.Column
