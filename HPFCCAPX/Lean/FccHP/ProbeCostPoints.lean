module

public import FccHP.ProbeCostPlace

/-! The four-bit input gives polynomial-time access at every computed index. Outside the fold range the point is zero. -/
@[expose] public section
namespace FccHP.ProbeCost
open Program NPComplete.CookLevin
open Format (Input Data unaries)
open Scan (cell flag)
open Column (reindex Read)
open Scan (Counts site)
open Seven Alphabet
variable {S X : Type} {src a b : S → Data} {i j k n m p g : S → ℕ} {N M K : ℕ} {R : ℚ}
variable {P : Source.Problem} {A : Source.Algorithm P}

structure Path (src : S → Data) (x : S → ℕ → Site) : Prop where
  get : ∀ {X : Type} {r : X → Data} (g : X → S), Output r (fun t => src (g t)) →
    ∀ {i : X → ℕ}, Value r i → Place r (fun t => x (g t) (i t))

variable {w : S → Word} {f : ∀ s, Protect.Bits (StepCode.size (w s))}

theorem point (p : Value src (fun s => (w s).length))
    (a : Output src (fun s => List.ofFn (f s))) (q : Value src i) :
    Place src (fun s => StepCode.points (StepCode.parse (w s) (f s)) (i s)) := by
  let c := fun s d => if i s < (w s).length then
    Scan.counts (List.ofFn (f s)) 0 (i s) d else 0
  have b := place c (fun d => (q.lt p).choose (counter a (constant _ 0) q d) (constant _ 0))
  refine b.congr ?_
  intro s
  by_cases h : i s < (w s).length
  · have e := Scan.displacement (f s) 0 (i s) (by omega)
    simpa [c,h,StepCode.points,StepCode.trace] using e
  simp [StepCode.points,h,c,site]

theorem path (h : Output src (fun s => Format.letters (w s)))
    (a : Output src (fun s => List.ofFn (f s))) :
    Path src (fun s => StepCode.points (StepCode.parse (w s) (f s))) := by
  have p := h.length.congr (fun s => Format.letters_length (w s))
  constructor
  intro X r g u i q
  exact point (w := fun t => w (g t)) (f := fun t => f (g t))
    (reindex p g u) (GateTape.post a g u) q
end FccHP.ProbeCost
