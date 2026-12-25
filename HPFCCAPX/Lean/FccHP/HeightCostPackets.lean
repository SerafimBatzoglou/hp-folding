module

public import FccHP.HeightCostRate

/-! The number of leaves is an iterated product. The proof bounds each visited layer and its arity even when the input has no vertices. -/
@[expose] public section
namespace FccHP.HeightCost
open Port (endpoint Fast)
open Program NPComplete.CookLevin Coding
open Format (Input)
open Column (reindex Read Family)
open Scan (cell flag)
open Iterate (Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {v l : S → ℕ} {T W : ℕ} {R : ℚ}
variable {r : ℕ}

theorem packetsCost (big : Large r) (p : Value src n) (q : Value src k)
    (v : ∀ s, k s ≤ height big (n s)) :
    Value src (fun s => packets r (k s)) := by
  refine Stages.run q (((constant _ (2^(2*r))).add p).add (constant _ 1))
    (fun _ i => unaries (packets r i)) (constant _ 1) ?_ ?_
  · intro s i e
    exact (Format.length_nat _).le.trans (Nat.succ_le_succ (packets_bound big (e.trans (v s))))
  intro X z g u j a b
  have y : Value z (fun x => packets r (j x).val) := b
  have d := arityCost big (reindex p g u) a (fun x => (j x).isLt.trans_le (v _))
  exact (d.mul y).congr fun _ => by rw [packets]

theorem shape (big : Large r) (p : Value src n) :
    Value src (fun s => height big (n s)) ∧
    Value src (fun s => Coding.width r (height big (n s))) ∧
    Value src (fun s => packets r (height big (n s))) :=
  let h := heightCost big p
  ⟨h,widthCost big p h (fun _ => le_rfl),packetsCost big p h (fun _ => le_rfl)⟩

end FccHP.HeightCost
