module

public import FccHP.PolyCostEntries

/-! Polynomial-time entry producers for sum, scalar multiplication and taking the low coefficients. -/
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

theorem add (p : Ops src L) (a : Vec src L u) (b : Vec src L v) :
    Vec src L (fun s => Tape.sum (u s) (v s)) := by
  apply build ((maxCost a.parts.1 b.parts.1).congr fun _ => (sumLength _ _).symm)
  intro X z g w j t
  have f := p.pull g w
  exact eq (f.add ((a.pull g w).atIndex f t) ((b.pull g w).atIndex f t))
    (fun _ => (sumAt _ _ _).symm)

theorem scale (p : Ops src L) (d : Element src L x) (a : Vec src L u) :
    Vec src L (fun s => Tape.scale (x s) (u s)) := by
  apply build (a.parts.1.congr fun _ => by simp [Tape.scale])
  intro X z g w j t
  have f := p.pull g w
  exact eq (f.mul (pull d g w) ((a.pull g w).atIndex f t)) (fun _ => (scaled _ _ _).symm)

theorem take (p : Ops src L) (m : Value src n) (a : Vec src L u) :
    Vec src L (fun s => (u s).take (n s)) := by
  apply build ((minCost m a.parts.1).congr fun _ => List.length_take.symm)
  intro X z g w j t
  exact eq ((a.pull g w).atIndex (p.pull g w) t) (fun x => (taken _ _ (j x)).symm)

theorem trim (p : Ops src L) (m : Value src n) (b : Vec src L v) (a : Vec src L u) :
    Vec src L (fun s => Tape.trim (n s) (v s) (u s)) := by
  have d := eq (a.atIndex p m) (y := fun s => -coeff (u s) (n s))
    (fun _ => (FieldTable.neg _ _).symm)
  exact take p m (add p a (scale p d b))

end FccHP.PolyCost
