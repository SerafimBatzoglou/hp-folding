module

public import FccHP.UnaryField

/-! Recover Hadamard coordinates directly from the little-endian finite function numbering. -/
@[expose] public section
namespace FccHP.Unary
open Port (endpoint Fast)
open Program NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N t : ℕ}

theorem digit (x : ZMod 2) : (Protect.digit x).toNat = x.val := by
  change (finTwoEquiv ((Protect.order 2).symm x)).toNat = _
  rw [← residue]
  generalize (Protect.order 2).symm x = i
  fin_cases i <;> rfl

theorem coordinate {b : ℕ} (x : Protect.Symbol b) (i : Fin b) :
    ((Protect.pack b).symm x i).val = x.val / 2^i.val % 2 := rfl

def dot (b x y : ℕ) :=
  (∑ j : Fin b, ((x / 2^j.val) % 2) * ((y / 2^j.val) % 2)) % 2

theorem dot_eq {b : ℕ} (x y : Protect.Symbol b) :
    dot b x.val y.val = (Protect.inner x y).toNat := by
  rw [Protect.inner,digit,Protect.raw,dot,← ZMod.val_natCast,Nat.cast_sum]
  apply congrArg ZMod.val
  apply Finset.sum_congr rfl
  intro i _
  rw [← coordinate x i,← coordinate y i,Nat.cast_mul,
    ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]

theorem dotCost (p : Value src n) (q : Value src m) (h : ∀ s, 2^(n s) ≤ m s)
    (a : Value src i) (b : Value src j) :
    Value src (fun s => dot (n s) (i s) (j s)) := by
  refine Value.mod (unarySum p (fun s r =>
    (i s / 2^r.val % 2) * (j s / 2^r.val % 2)) ?_) (constant src 2)
  intro X r g u l v
  have t := pow v (Column.reindex q g u)
    (fun x => (Nat.pow_le_pow_right (by decide) (l x).isLt.le).trans (h _))
  have k := constant r 2
  exact (((Column.reindex a g u).div t).mod k).mul (((Column.reindex b g u).div t).mod k)

end FccHP.Unary
