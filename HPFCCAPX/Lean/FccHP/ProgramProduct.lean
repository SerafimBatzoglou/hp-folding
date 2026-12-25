module

public import FccHP.WalkSide

/-! Decompose product codes with a variable radix. Restrict computed data to any family of inputs. -/
@[expose] public section
namespace FccHP.Program
open Port (endpoint Fast)
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k : S → ℕ} {N n m t : ℕ}

theorem Output.pre (p : Output src a) (f : X → S) :
    Output (fun x => src (f x)) (fun x => a (f x)) := by
  obtain ⟨g,h,e⟩ := p
  exact ⟨g,h,fun x => e (f x)⟩

theorem Value.pre (p : Value src i) (f : X → S) :
    Value (fun x => src (f x)) (fun x => i (f x)) := p.word.pre f

variable {U V : S → Type}

def Index (src : S → Data) (e : ∀ s, Number (U s)) (u : ∀ s, U s) :=
  Value src (fun s => ((e s).id (u s)).val)

theorem unpair (a : ∀ s, Number (U s)) (b : ∀ s, Number (V s))
    (p : ∀ s, U s × V s) (r : Value src (fun s => (b s).size))
    (h : Index src (fun s => (a s).prod (b s)) p) :
    Index src a (fun s => (p s).1) ∧ Index src b (fun s => (p s).2) := by
  unfold Index at h
  have w (s : S) := finProdFinEquiv.symm_apply_apply
    ((a s).id (p s).1,(b s).id (p s).2)
  exact ⟨(h.div r).congr fun s => congrArg (fun z => z.1.val) (w s),
    (h.mod r).congr fun s => congrArg (fun z => z.2.val) (w s)⟩

theorem pair (a : ∀ s, Number (U s)) (b : ∀ s, Number (V s))
    (p : ∀ s, U s × V s) (r : Value src (fun s => (b s).size))
    (h : Index src a (fun s => (p s).1)) (g : Index src b (fun s => (p s).2)) :
    Index src (fun s => (a s).prod (b s)) p := by
  unfold Index at *
  exact g.add (r.mul h)

end FccHP.Program
