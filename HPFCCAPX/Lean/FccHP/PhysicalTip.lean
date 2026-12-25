module

public import FccHP.PhysicalShift

/-! Compare a predicted site against all returning tips of a fixed packet. Only their common offset depends on the other packets. -/
@[expose] public section
namespace FccHP.Physical
open Program NPComplete.CookLevin
open Format (Input Data unaries)
open Scan (cell flag)
open Column (reindex Read)
open Scan (Counts site)
open Seven Alphabet ProbeCost
variable {S X : Type} {src a b : S → Data} {i j k n m p g : S → ℕ} {N M K : ℕ} {R : ℚ}
variable {D E : Type} {bits : ℕ} {pos : 0 < bits} {d o : S → ℕ}
variable {P : Source.Problem} {A : Source.Algorithm P}

variable {x : S → ℕ → Site} {y : S → Site}

theorem pointAt (a : Path src x) (b : Value src o) (j : ℕ) :
    Place src (fun s => x s (o s+j)) := a.get id (input _) (b.add (constant _ j))

theorem anyTip (a : Path src x) (b : Value src o) (z : Place src y)
    (l : List (ℕ × ℕ)) :
    Holds src (fun s => ((l.map (shift (o s))).any
      (fun v => decide (x s v.2 = y s))) = true) := by
  induction l with
  | nil => exact Holds.constant _ (false = true)
  | cons i l ih =>
    refine ((holds ((pointAt a b i.2).eq z)).or ih).iff ?_
    intro s
    simp [shift]

theorem contains (a : Path src x) (b : Value src o) (z : Place src y)
    {L : Alphabet N M K} (t : Tag N) (xs : S → List (Tag N)) (u : Fixed src xs) :
    Holds src (fun s => ((L.ports t (o s) (xs s)).any
      (fun v => decide (x s v.2 = y s))) = true) := by
  refine u.value (fun ls s => mark (((L.ports t (o s) ls).any
      (fun v => decide (x s v.2 = y s))) = true)) ?_
  intro ls
  refine Value.congr (anyTip a b z (L.ports t 0 ls)) ?_
  intro s
  rw [ports L t (o s)]
end FccHP.Physical
