module

public import FccHP.PolyCostForward

/-! Combine total transducers even when correctness on each branch is only known under the corresponding test. -/
@[expose] public section
namespace FccHP.RecoverCost
open Program NPComplete.CookLevin
open Format (Input Data unaries)
open Scan (cell flag)
open Column (reindex)
variable {S X : Type} {src a b : S → Data} {i j k n : S → ℕ} {N M K : ℕ} {R : ℚ}
variable {P : Source.Problem} {A : Source.Algorithm P}

theorem choose {H : S → Prop} [DecidablePred H] (p : Value src (fun s => flag (H s)))
    (q : Output src a) (r : Output src b) :
    Output src (fun s => if H s then a s else b s) :=
  ((q.take (p.choose q.length (constant src 0))).append
    (r.take (p.choose (constant src 0) r.length))).congr fun s => by
      by_cases h : H s <;> simp [h]

theorem branch {H : S → Prop} [DecidablePred H] (p : Value src (fun s => flag (H s)))
    (q : Output (fun x : Subtype H => src x.val) (fun x => a x.val))
    (r : Output (fun x : {s // ¬ H s} => src x.val) (fun x => a x.val)) :
    Output src a := by
  obtain ⟨f,u,v⟩ := q
  obtain ⟨g,w,z⟩ := r
  refine (choose p ((input src).apply u) ((input src).apply w)).congr ?_
  intro s
  by_cases h : H s
  · rw [ite_eq_left h]; exact v ⟨s,h⟩
  rw [ite_eq_right h]; exact z ⟨s,h⟩
end FccHP.RecoverCost
