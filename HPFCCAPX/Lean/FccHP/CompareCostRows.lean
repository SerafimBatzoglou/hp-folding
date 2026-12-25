module

public import FccHP.CompareCostView

/-! The comparator adds a true seed, one test per objective digit, and a final feasibility and overflow gate. -/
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

variable (B : Bundle T N) (d : Threshold.Mode) (z : ℕ)

def seed : Flat.Node := ⟨rank B.C.out, rank B.ok, fun _ _ => true⟩
def row (j : ℕ) : Flat.Node := ⟨T+(N+j),rank (B.data j),test d (bit z j)⟩
def finalRow (m : ℕ) : Flat.Node := ⟨T+(N+m),rank B.ok,Valuation.finish m d z⟩

theorem through (k : ℕ) :
    nodes (B.loop d z k).C = (nodes B.C ++ [seed B]) ++
      List.ofFn (fun j : Fin k => row B d z j.val) := by
  induction k with
  | zero =>
    simp only [Bundle.loop,Bundle.add,pushNodes,List.ofFn_zero,List.append_nil]
    rfl
  | succ k ih =>
    rw [Bundle.loop,Bundle.add]
    simp only [pushNodes,ih,out,keepData,List.ofFn_succ',List.concat_eq_append,List.append_assoc]
    rfl

theorem table (m : ℕ) :
    nodes (B.comparator d z m) =
      ((nodes B.C ++ [seed B]) ++ List.ofFn (fun j : Fin m => row B d z j.val)) ++
      [finalRow B d z m] := by
  simp only [Bundle.comparator,Bundle.add,pushNodes,through,out,keepOk]
  rfl

end FccHP.CompareCost
