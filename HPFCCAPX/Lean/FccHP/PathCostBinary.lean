module

public import FccHP.WordPrintEncoder

/-! Read arbitrary bits of a unary input by successive halving. This includes leading zeros and does not materialize the power of two. -/
@[expose] public section
namespace FccHP.PathCost
open Port (endpoint Fast)
open Program NPComplete.CookLevin Coding
open Format (Input)
open Column (reindex Read Family)
open Scan (cell flag)
open Iterate (Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {v l : S → ℕ} {T W : ℕ} {R : ℚ}
variable {r : ℕ}

theorem shift (a : Value src n) (b : Value src k) :
    Value src (fun s => n s / 2^k s) := by
  refine Unary.iterate b a (fun s i => n s / 2^i)
    (a.congr (fun _ => by simp)) (fun _ _ _ => Nat.div_le_self _ _) ?_
  intro X z g u j h w
  exact (w.div (constant _ 2)).congr fun _ => by rw [pow_succ,Nat.div_div_eq_div_mul]

theorem binary (a : Value src n) (b : Value src k) :
    Value src (fun s => ((n s).testBit (k s)).toNat) := by
  refine ((shift a b).mod (constant _ 2)).congr ?_
  intro s
  rw [Nat.testBit]
  simp only [Nat.shiftRight_eq_div_pow,Nat.one_and_eq_mod_two]
  have t := Nat.mod_lt (n s / 2^k s) (by decide : 0 < 2)
  interval_cases e : n s / 2^k s % 2 <;> rfl

theorem root (big : Large r) (a : Value src n) (i : ∀ s, Fin (n s))
    (p : Value src (fun s => (i s).val)) :
    Output src (fun s => List.ofFn (Tripartite.rootID big (i s))) := by
  let w := fun s => width r (height big (n s))
  have t := (HeightCost.shape big a).2.1
  obtain ⟨g,v⟩ := Batch.setup src w
  have h := Issue.singleton (b := fun x : Batch.Items w => Tripartite.rootID big (i x.1) x.2)
    (binary (reindex p _ g) v)
  exact (Batch.each t (fun s j => [Tripartite.rootID big (i s) j]) h).congr
    (fun _ => Issue.joinBits _)

end FccHP.PathCost
