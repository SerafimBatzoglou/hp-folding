module

public import FccHP.RecoverCostSolution

/-! Compare two unbounded binary objectives with a one-bit carry from low to high. The unary state has at most two cells. -/
@[expose] public section
namespace FccHP.RecoverCost
open Program NPComplete.CookLevin
open Format (Input Data unaries)
open Scan (cell flag)
open Column (reindex)
variable {S X : Type} {src a b : S → Data} {i j k n : S → ℕ} {N M K : ℕ} {R : ℚ}
variable {P : Source.Problem} {A : Source.Algorithm P}

open Valuation
def carry (x y : ℕ → Bool) (i : ℕ) := flag (low x i ≤ low y i)

theorem next (x y : ℕ → Bool) (i : ℕ) :
    (if (x i).toNat = (y i).toNat then carry x y i
     else flag ((x i).toNat < (y i).toNat)) = carry x y (i+1) := by
  have a := Valuation.range x i
  have b := Valuation.range y i
  cases e : x i <;> cases f : y i <;> simp [e,f,carry,low,flag] <;> omega

theorem compare {x y : S → ℕ → Bool} (p : Value src n)
    (a : Column.Read src n (fun s i => (x s i.val).toNat))
    (b : Column.Read src n (fun s i => (y s i.val).toNat)) :
    Value src (fun s => flag (low (x s) (n s) ≤ low (y s) (n s))) := by
  refine Stages.run p (constant _ 2) (fun s j => unaries (carry (x s) (y s) j))
    (constant _ 1).word ?_ ?_
  · intro s j _
    have e : ∀ k, (unaries k).length = k+1 := Format.length_nat
    rw [e]
    unfold carry flag
    split <;> decide
  intro X r g u j v h
  have w := a.atRow g u j v
  have z := b.atRow g u j v
  have t : Value r (fun l => carry (x (g l)) (y (g l)) (j l).val) := h
  exact (((w.eq z).choose t (w.lt z)).congr (j := fun l =>
    carry (x (g l)) (y (g l)) ((j l).val+1)) (fun _ => next _ _ _)).word
end FccHP.RecoverCost
