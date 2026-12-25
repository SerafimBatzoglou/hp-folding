module

public import FccHP.PolyCostOutput

/-! Identify the computed bits with the exact tape rule used in the code tree, preserving the port numbering and all field coordinates. -/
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

def modList (r i : ℕ) := Tape.modulus (fieldAt r i).mark (depth r i * 8)

theorem same (big : Large r) (i : ℕ) (w : Symbol r (i+1)) (z : Coding.Port r i)
    (j : Fin (width r i)) :
    formula (idOf (fieldAt r i) (Tower.number big i z))
        (eval (fieldAt r i) (Tower.number big i z) (modList r i) w)
        (2*rate r i) (20*rate r i) j.val =
      (Tape.rule big i (w,z) j).toNat :=
  bit_eq (B := 2*rate r i) (Tower.number big i) (Tower.number big i z)
    (fun n => Tape.value (Tower.number big i z) (Tape.reps (modList r i) w n)) _ j

theorem ruleBit (big : Large r) (p : Value src n) (q : Value src i)
    (e : ∀ s, i s < height big (n s))
    (a : ∀ s, Symbol r (i s+1)) (h : Output src (fun s => List.ofFn (a s)))
    (z : ∀ s, Coding.Port r (i s)) (b : Value src (fun s => (z s).val))
    (j : ∀ s, Fin (width r (i s))) (v : Value src (fun s => (j s).val)) :
    Value src (fun s => (Tape.rule big (i s) (a s,z s) (j s)).toNat) := by
  obtain ⟨f,x⟩ := FieldTable.internal big p q e z b
  have d := HeightCost.depthCost big p q (fun s => (e s).le)
  have t := HeightCost.rateCost big p q (fun s => (e s).le)
  have m := HeightCost.widthCost big p (q.add (constant _ 1)) e
  have u := modulus f (d.mul (constant _ 8)) m (fun s => (Tower.width_eq big (i s)).ge)
  exact (digit (w := a) f m u h x ((constant _ 2).mul t) ((constant _ 20).mul t) v).congr
    fun s => same big (i s) (a s) (z s) (j s)

end FccHP.PolyCost
