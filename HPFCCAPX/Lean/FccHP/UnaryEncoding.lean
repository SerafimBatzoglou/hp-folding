module

public import FccHP.UnaryInner

/-! Decode the output block and mask, including the prescribed encoding of zero on unused blocks. -/
@[expose] public section
namespace FccHP.Unary
open Port (endpoint Fast)
open Program NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N t : ℕ}

variable (p : Value src n)
  (y : ∀ s, Fin (Protect.length (n s))) (w : Value src (fun s => (y s).val))

include p w in
theorem sample : Value src (fun s => (Verifier.sampleAt (n s) (y s)).val) :=
  (w.div (radix p)).mod (prime p)

include p w in
theorem encodeAt (z : ∀ s, ZMod (Protect.prime (n s)))
    (v : Value src (fun s => (z s).val)) :
    Value src (fun s => (Verifier.encodeAt (n s) (y s) (z s)).toNat) := by
  have a := radix p
  let j := fun s => Verifier.point (n s) (y s)
  have u : Value src (fun s => (j s).1.val) := w.div a
  have d : Value src (fun s => (j s).2.val) := w.mod a
  let b := fun s => if (j s).1.val < Protect.prime (n s) then
    Fin.castLE (Protect.fit (n s)) ((Protect.order _).symm (z s)) else 0
  have e : Value src (fun s => (b s).val) := by
    refine ((u.lt (prime p)).choose v (constant _ 0)).congr ?_
    intro s
    unfold b
    split
    · exact (residue _ _).symm
    rfl
  exact (dotCost (width p) a (fun _ => le_rfl) e d).congr
    fun s => dot_eq (b s) (j s).2

end FccHP.Unary
