module

public import FccHP.LimitIterate

/-! Amplification as a total raw-string transducer. The cap comes from the proved size polynomial in the original graph and its computed header. -/
@[expose] public section
namespace FccHP.Limit
open Port (endpoint Fast)
open Program
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k : S → ℕ} {N n m t : ℕ}

open GraphTape (Seed)

theorem clock : Output GraphTape.input Seed.start :=
  ((input GraphTape.input).apply Halve.start).congr Halve.attach_eq

theorem count : Value GraphTape.input Seed.rounds := by
  obtain ⟨p⟩ := Halve.projection
  obtain ⟨m⟩ := Halve.machine
  have w : Fast Halve.count := ⟨p.comp m⟩
  exact ((input GraphTape.input).apply w).congr fun s => Halve.count_eq s.initial

theorem amplification (h : 0 < t) :
    Output GraphTape.input (GraphTape.output t) := by
  obtain ⟨f,p,e⟩ := Issue.step t
  have b := poly clock (Seed.space t)
  have w := Limit.exact p count b (fun s => s.payload t) (input GraphTape.input)
    (GraphTape.ready h e) (fun s _ a => s.fits h a)
  refine w.congr ?_
  intro s
  rw [GraphTape.stored]
  change GraphTape.encode (Materialize.amplify s.initial t) = _
  rw [Materialize.amplify_eq]
  rfl

theorem total (h : 0 < t) :
    ∃ f, Nonempty (TM0ComputableInPolyTime id id f) ∧
      ∀ s : Seed, f (GraphTape.input s) = GraphTape.output t s :=
  amplification h

end FccHP.Limit
