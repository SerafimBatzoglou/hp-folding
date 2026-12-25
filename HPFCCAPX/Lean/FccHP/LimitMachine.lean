module

public import FccHP.LimitState

/-! Initialize the capped process and remove its cap at the end, using total polynomial-time implementations of all three inputs. -/
@[expose] public section
namespace FccHP.Limit
open Port (endpoint Fast)
open Program
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k : S → ℕ} {N n m t : ℕ}

theorem start (f : Data → Data) (x : Data → Task) (r : Value id (fun s => (x s).rounds))
    (q : Value id (fun s => (x s).cap)) (u : Output id (fun s => (x s).raw)) :
    Fast (fun s => (process f).src (x s)) := by
  have b := ((constant id 2).mul r).add (constant id 1)
  exact Batch.fast ((b.word.append ((constant id 0).word.append
    (q.word.append u))).congr (fun _ => (Port.clock _ _).symm))

theorem machine {f : Data → Data} (p : Fast f) (x : Data → Task)
    (r : Value id (fun s => (x s).rounds)) (q : Value id (fun s => (x s).cap))
    (u : Output id (fun s => (x s).raw)) :
    Fast (fun s => run f (x s) (x s).rounds) := by
  obtain ⟨g,⟨v⟩,e⟩ := update f p
  obtain ⟨b⟩ := (process f).iterate v e
  obtain ⟨w⟩ := start f x r q u
  let init : TM0ComputableInPolyTime id (fun s => (process f).src (x s)) id :=
    Keep.retype w id (fun _ => rfl) (fun _ => rfl)
  let step : TM0ComputableInPolyTime (fun s => (process f).src (x s)) id
      (fun s => (process f).value (x s)) :=
    Keep.retype b x (fun _ => rfl) (fun _ => rfl)
  have h : Output id (fun s => data f (x s) (x s).rounds) :=
    ⟨_,⟨init.comp step⟩,fun _ => rfl⟩
  exact Batch.fast (h.strip.congr fun _ => Keep.strip_ok _ _)

end FccHP.Limit
