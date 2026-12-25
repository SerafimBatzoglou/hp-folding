module

public import FccHP.ProgramSlice

/-! Iteration records carry the next row number, the original binary input, and all previously emitted bits. -/
@[expose] public section
namespace FccHP.Batch
open Port (endpoint Fast)
open Program
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k : S → ℕ} {N n m t : ℕ}

def pack (j : ℕ) (u a : Data) := unaries j ++ (unaries u.length ++ (u ++ a))

theorem packCost (p : Value src i) (q : Output src a) (r : Output src b) :
    Output src (fun s => pack (i s) (a s) (b s)) :=
  p.word.append (q.length.word.append (q.append r))

theorem read (p : Output src (fun s => pack (i s) (a s) (b s))) :
    Value src i ∧ Output src a ∧ Output src b := by
  have v := (p.field 0).congr (j := i) (fun s => Port.head _ _)
  have w : Output src (fun s => unaries (a s).length ++ (a s ++ b s)) :=
    p.strip.congr fun s => Keep.strip_ok _ _
  have n : Value src (fun s => (a s).length) := (w.field 0).congr fun s => Port.head _ _
  have d : Output src (fun s => a s ++ b s) := w.strip.congr fun s => Keep.strip_ok _ _
  exact ⟨v,(d.take n).congr (fun _ => List.take_left), (d.drop n).congr (fun _ => List.drop_left)⟩

theorem fast {f : Data → Data} (p : Output id f) : Fast f := by
  obtain ⟨g,h,r⟩ := p
  exact (show g = f from funext r) ▸ h

theorem empty (src : S → Data) : Output src (fun _ => []) := by
  obtain ⟨p⟩ := Series.compile (F := fun _ => []) (Series.empty home) (by decide) (by decide)
  exact (input src).apply ⟨p.unary⟩

end FccHP.Batch
