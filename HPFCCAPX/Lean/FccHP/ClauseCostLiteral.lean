module

public import FccHP.ClauseCostLabel

/-! Compute each three-literal entry of a private comparison chain, including the terminal check on its acceptance table. -/
@[expose] public section
namespace FccHP.ClauseCost
open Port (endpoint Fast)
open Program NPComplete.CookLevin Clause
open Format (Input)
open Column (reindex Read Family)
open Scan (cell flag)
open Iterate (Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {v l t : S → ℕ} {T W : ℕ} {R : ℚ}
variable {G : ∀ s, Iterate.System (n s)} {F : ∀ s, Formula (v s) (l s)}

variable {T : ∀ s, Test.System (v s) (m s) W}

theorem literal (p : Checks src T) {r : X → Data} (g : X → S)
    (u : Output r (fun x => src (g x))) (e : ∀ x, Fin (m (g x)))
    (q : Value r (fun x => (e x).val)) (d : Fin 3) (b : Test.Pattern W) (a : Test.Step W) :
    Value r (fun x => (Test.literal (T (g x)) d ((e x,b),a)).1.val) ∧
    Value r (fun x => (Test.literal (T (g x)) d ((e x,b),a)).2.toNat) := by
  have f := flagCost (reindex p.vars g u) e q b
  cases a with
  | inl z =>
    cases z with
    | false => exact ⟨f 0,constant _ 1⟩
    | true =>
      by_cases h : d = 0
      · simpa only [Test.literal,ite_eq_left h] using
          And.intro (f (Fin.last W)) ((p.table b).atRow g u e q)
      simpa only [Test.literal,ite_eq_right h] using And.intro (f (Fin.last W)) (constant r false.toNat)
  | inr j =>
    by_cases h : d = 0
    · simp only [Test.literal,ite_eq_left h]
      exact ⟨f j.castSucc,constant _ 0⟩
    by_cases k : d = 1
    · simp only [Test.literal,ite_eq_right h,ite_eq_left k]
      exact ⟨(p.pin j).atRow g u e q,constant _ _⟩
    simp only [Test.literal,ite_eq_right h,ite_eq_right k]
    exact ⟨f j.succ,constant _ 1⟩

end FccHP.ClauseCost
