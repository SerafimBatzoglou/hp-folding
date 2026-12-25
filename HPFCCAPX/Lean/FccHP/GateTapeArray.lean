module

public import FccHP.GateTapeScan

/-! Read a full column of variable-width wire numbers. Stop precisely at its end even when the following truth table begins with zeros. -/
@[expose] public section
namespace FccHP.GateTape
open Port (endpoint Fast)
open Program Series NPComplete.CookLevin Verifier
open Format (Input)
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k t n m : S → ℕ} {N T M : ℕ}

theorem post {r : X → Data} (p : Output src a) (g : X → S)
    (u : Output r (fun x => src (g x))) : Output r (fun x => a (g x)) := by
  obtain ⟨f,h,e⟩ := p
  exact (u.apply h).congr fun x => e (g x)

def wires (f : Fin N → Wire T M) := (Format.rows (Format.wire T M) N).write f

theorem array (f : Fin N → Wire T M) :
    wires f = Access.array (finSumFinEquiv ∘ f) := by
  rw [wires,Access.array,Flat.rows,Flat.rows]
  rfl

theorem wiresCost (p : Value src n) (f : ∀ s, Fin (n s) → Wire (t s) (m s))
    (q : Output src (fun s => wires (f s) ++ b s)) :
    Column.Read src n (fun s j => Layout.rank (f s j)) ∧ Output src b := by
  have a := q.congr (b := fun s => Access.array (finSumFinEquiv ∘ f s) ++ b s)
    (fun s => by rw [array])
  constructor
  · obtain ⟨u,v⟩ := Batch.setup src n
    exact (read (post a (fun x : Batch.Items n => x.1) u) v).congr
      fun x => Access.read _ _ x.2
  refine (a.drop (boundary a p)).congr ?_
  intro s
  rw [Access.endOf,List.drop_left]

def truth (f : Fin N → Bool → Bool → Bool) := (Format.rows Format.truth N).write f

theorem truthLen (f : Fin N → Bool → Bool → Bool) : (truth f).length = N*4 := by
  rw [truth,Flat.rows]
  change (Series.join _).length = _
  simp [Series.size,Format.length_truth]

end FccHP.GateTape
