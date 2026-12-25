module

public import FccHP.CompareCostMode

/-! Read gate extension in the same flat column format as the source compiler. -/
@[expose] public section
namespace FccHP.CompareCost
open Port (endpoint Fast)
open Program NPComplete.CookLevin Valuation Verifier Layout
open Format (Input)
open Column (reindex)
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {t : S → ℕ} {T : ℕ} {R : ℚ}

def nodes (C : Circuit T N) := List.ofFn (Flat.entries C)

theorem pushNodes (C : Circuit T N) (x y : Wire T N) (op : Bool → Bool → Bool) :
    nodes (push C x y op) = nodes C ++ [⟨rank x,rank y,op⟩] := by
  rw [nodes,nodes,List.ofFn_succ',List.concat_eq_append]
  simp only [Flat.entries,push,Valuation.side,selectGate_last,selectGate_old,same_rank]
  rfl

variable (B : Bundle T N) (d : Threshold.Mode) (z : ℕ)

theorem keepOk (k : ℕ) : rank (B.loop d z k).ok = rank B.ok := by
  induction k with
  | zero => simp only [Bundle.loop,Bundle.add,same_rank]
  | succ k ih => simp only [Bundle.loop,Bundle.add,same_rank,ih]

theorem keepData (k j : ℕ) : rank ((B.loop d z k).data j) = rank (B.data j) := by
  induction k with
  | zero => simp only [Bundle.loop,Bundle.add,Function.comp_apply,same_rank]
  | succ k ih => simp only [Bundle.loop,Bundle.add,Function.comp_apply,same_rank,ih]

theorem out (k : ℕ) : rank (B.loop d z k).C.out = T+(N+k) := by
  cases k with
  | zero => rfl
  | succ k =>
    change T+(N+1+k) = T+(N+(k+1))
    omega

end FccHP.CompareCost
