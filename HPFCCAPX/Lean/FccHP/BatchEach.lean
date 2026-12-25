module

public import FccHP.BatchMachine

/-! Use a polynomial-time indexed computation as a writer of a variable number of variable-length rows. -/
@[expose] public section
namespace FccHP.Batch
open Port (endpoint Fast)
open Program
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k : S → ℕ} {N n m t : ℕ}

abbrev Items (i : S → ℕ) := (s : S) × Fin (i s)

def codes (src : S → Data) (i : S → ℕ) (x : Items i) :=
  request x.2.val (src x.1)

theorem setup (src : S → Data) (i : S → ℕ) :
    Output (codes src i) (fun x => src x.1) ∧
    Value (codes src i) (fun x => x.2.val) := by
  have p := input (codes src i)
  exact ⟨p.strip.congr (fun _ => Keep.strip_ok _ _),(p.field 0).congr (fun _ => Port.head _ _)⟩

theorem each (h : Value src i) (f : ∀ s, Fin (i s) → Data)
    (p : Output (codes src i) (fun x => f x.1 x.2)) :
    Output src (fun s => Series.join (f s)) := by
  obtain ⟨w,g,e⟩ := p
  refine (accumulate g h).congr ?_
  intro s
  rw [accEq]
  exact congrArg Series.join (funext fun j => e ⟨s,j⟩)

end FccHP.Batch
