module

public import FccHP.GateTapeInput

/-! At step k store all witness bits and the true values of the first k gates. Topological order guarantees every operand is already present. -/
@[expose] public section
namespace FccHP.Evaluate
open Port (endpoint Fast)
open Program NPComplete.CookLevin Verifier Protect
open GateTape (atBit)
open Format (Input)
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k t n m : S → ℕ} {N T M : ℕ}
variable {C : ∀ s, Circuit (t s) (n s)} {w : ∀ s, Bits (t s)}

def outputs (A : Circuit T N) (v : Bits T) : Bits N :=
  fun i => A.state v (.inr i)

def prefixBits (A : Circuit T N) (v : Bits T) (k : ℕ) :=
  List.ofFn v ++ (List.ofFn (outputs A v)).take k

theorem wire (A : Circuit T N) (v : Bits T) (k : ℕ) (x : Wire T N)
    (h : ∀ j, x = .inr j → j.val < k) :
    cell (prefixBits A v k) (Layout.rank x) = (A.state v x).toNat := by
  cases x with
  | inl i =>
    change cell _ i.val = (v i).toNat
    rw [prefixBits,Scan.cell,List.getElem?_append_left (by simp)]
    exact Scan.read_cell v i
  | inr j =>
    change cell _ (T+j.val) = (outputs A v j).toNat
    rw [prefixBits,Access.drop_cell]
    have eq : (List.ofFn v).length = T := List.length_ofFn
    have d (a : Data) : (List.ofFn v ++ a).drop T = a := by
      simpa only [eq] using (List.drop_left (l₁ := List.ofFn v) (l₂ := a))
    rw [d,Scan.cell,List.getElem?_take,ite_eq_left (h j rfl)]
    exact Scan.read_cell (outputs A v) j

theorem append (A : Circuit T N) (v : Bits T) (j : Fin N) :
    prefixBits A v (j.val+1) =
      prefixBits A v j.val ++ [A.op j (A.state v (A.left j)) (A.state v (A.right j))] := by
  rw [prefixBits,prefixBits,List.append_assoc]
  have a : j.val < (List.ofFn (outputs A v)).length := by simp
  rw [List.take_succ_eq_append_getElem a,List.getElem_ofFn]
  have e := A.state_correct v j
  rw [show outputs A v j = _ from e]
  rfl

end FccHP.Evaluate
