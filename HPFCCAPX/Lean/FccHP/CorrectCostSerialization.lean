module

public import FccHP.CorrectCostMatrix

/-! Both conversions between row queries and the bounded elimination state. Zero-width matrices still carry their right-hand sides. -/
@[expose] public section
namespace FccHP.CorrectCost
open Program NPComplete.CookLevin
open Format (Input Data unaries)
open Scan (cell flag)
open Column (reindex Read)
open Scan (Counts site)
open Protect ProbeCost
open Physical (Rows Holds holds every le)
variable {S X : Type} {src a b : S → Data} {i j k t n m p g : S → ℕ} {N M K : ℕ} {R : ℚ}
variable {D E : Type} {bits : ℕ} {pos : 0 < bits} {d o : S → ℕ}
variable {P : Source.Problem} {A : Source.Algorithm P}

open Protect.Linear (Row)
variable {I : S → Type} {idx : ∀ s, Fin (n s) ≃ I s}
  {L : ∀ s, List (Row (F (t s)) (I s))} {A B : ∀ s, Row (F (t s)) (I s)}
  {x : ∀ s, I s → F (t s)}

theorem Table.write (p : Table src idx L) (a : Value src n) :
    Output src (fun s => tape (idx s) (L s)) := by
  have u : Arr src (fun s i => ((L s).get i).rhs) := ⟨fun g q i v => (p.get g q i v).rhs⟩
  have d : Arr src (fun s => flat (idx s) (L s)) := by
    constructor
    intro X r g h j v
    have z := reindex a g h
    have b := p.get g h (fun x => (finProdFinEquiv.symm (j x)).1) (v.div z)
    exact b.data.get id (input r) (fun x => (finProdFinEquiv.symm (j x)).2) (v.mod z)
  exact Batch.packCost (constant _ 0) (u.write p.rows) (d.write (p.rows.mul a))

theorem parse (a : Value src n) (b : Value src (fun s => (L s).length))
    (p : Output src (fun s => tape (idx s) (L s))) : Table src idx L := by
  obtain ⟨_,r,d⟩ := Batch.read (i := fun _ => 0)
    (a := fun s => array (fun i => ((L s).get i).rhs))
    (b := fun s => array (flat (idx s) (L s))) p
  have y := read (u := fun s i => ((L s).get i).rhs) r
  have f := read (u := fun s => flat (idx s) (L s)) d
  refine ⟨b,?_⟩
  intro X w g h i v
  refine ⟨y.get g h i v,⟨?_⟩⟩
  intro Y q l u j c
  refine (f.get (fun x => g (l x)) (GateTape.post h l u)
    (fun x => finProdFinEquiv (i (l x),j x))
    (c.add ((reindex (reindex a g h) l u).mul (reindex v l u)))).congr ?_
  intro x
  simp [flat]
end FccHP.CorrectCost
