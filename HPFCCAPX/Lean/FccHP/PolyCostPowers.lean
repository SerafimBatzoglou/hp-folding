module

public import FccHP.PolyCostInput

/-! Compute the j-th reduced power in j bounded steps. The squaring table is rebuilt from the current state only, and the old one is discarded. -/
@[expose] public section
namespace FccHP.PolyCost
open Port (endpoint Fast)
open Program NPComplete.CookLevin Coding Tower
open FieldTable (Ops idOf Element)
open Format (Input)
open Column (reindex Read Family)
open Scan (cell flag)
open Iterate (Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {l : S → ℕ} {T W : ℕ} {R : ℚ}
variable {r : ℕ} {L : ∀ s, Level (k s)}
variable {x y : ∀ s, (L s).F} {u v : ∀ s, List (L s).F}

variable {w : ∀ s, Seven.Bits (m s)}

theorem reps (p : Ops src L) (a : Value src m) (q : Value src j)
    (b : Vec src L u) (h : Output src (fun s => List.ofFn (w s))) :
    Vec src L (fun s => Tape.reps (u s) (w s) (j s)) := by
  refine Stages.run q (boundCost p a)
    (fun s t => data (L s) (Tape.reps (u s) (w s) t))
    (initial (w := w) p a h) (fun _ _ _ => dataSize _ _ (Tape.size _ _ _)) ?_
  intro X z g e i t r
  have y : Vec z (fun x => L (g x))
      (fun x => Tape.reps (u (g x)) (w (g x)) (i x).val) := r
  have f := p.pull g e
  exact reduce f (reindex a g e) (b.pull g e) (product f y y)

theorem evaluate (p : Ops src L) (a : Value src m) (q : Value src j)
    (b : Vec src L u) (h : Output src (fun s => List.ofFn (w s))) (d : Element src L x) :
    Element src L (fun s => Tape.value (x s) (Tape.reps (u s) (w s) (j s))) :=
  value p d (reps (w := w) p a q b h)

end FccHP.PolyCost
