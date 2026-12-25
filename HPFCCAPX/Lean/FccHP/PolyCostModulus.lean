module

public import FccHP.PolyCostPair

/-! Generate the exact modulus with bounded iteration, retaining both lists including all their zero coefficients. -/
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

theorem next (p : Ops src L) (h : Output src (fun s => packed (L s) (j s))) :
    Output src (fun s => packed (L s) (j s+1)) := by
  obtain ⟨a,b⟩ := parts (L := L) (j := j) h
  exact Batch.packCost (constant _ 0) (add p (product p a a) (product p b b)) (product p a b)

theorem pairs (p : Ops src L) (a : Value src j)
    (b : Value src m) (e : ∀ s, 2^j s ≤ m s) :
    Output src (fun s => packed (L s) (j s)) := by
  have c := boundCost p ((constant src 2).mul b)
  have w := cons p.one (empty src L)
  refine Stages.run a (((constant src 3).mul c).add (constant _ 2)) (fun s => packed (L s))
    (Batch.packCost (constant _ 0) (cons p.zero w) w) ?_ ?_
  · exact fun s _ h => packedSize _ ((Nat.pow_le_pow_right (by decide) h).trans (e s))
  intro X z g u i q h
  exact next (j := fun t => (i t).val) (p.pull g u) h

theorem modulus (p : Ops src L) (a : Value src j)
    (b : Value src m) (e : ∀ s, 2^j s ≤ m s) :
    Vec src L (fun s => Tape.modulus (L s).mark (j s)) := by
  obtain ⟨x,y⟩ := parts (j := j) (L := L) (pairs p a b e)
  exact add p x (scale p p.mark y)

end FccHP.PolyCost
