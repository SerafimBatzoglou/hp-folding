module

public import FccHP.ColumnNet

/-! Close the unary machine calculus under source-dependent bounded sums. Tabulation charges for every summand. -/
@[expose] public section
namespace FccHP.Unary
open Port (endpoint Fast)
open Program NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N t : ℕ}

theorem sum (p : Value src n) (f : ∀ s, Fin (n s) → ℕ) (q : Column.Read src n f) :
    Value src (fun s => ∑ j, f s j) := by
  have w := Batch.each p (fun s j => unaries (f s j)) q
  refine (w.length.sub p).congr ?_
  intro s
  have h (k : ℕ) : (unaries k).length = k+1 := Format.length_nat _
  simp [Series.size,h,Finset.sum_add_distrib]

theorem unarySum (p : Value src n) (f : ∀ s, Fin (n s) → ℕ)
    (q : ∀ {X : Type} {r : X → Data} (g : X → S), Output r (fun x => src (g x)) →
      ∀ j : ∀ x, Fin (n (g x)), Value r (fun x => (j x).val) →
      Value r (fun x => f (g x) (j x))) :
    Value src (fun s => ∑ j, f s j) := by
  obtain ⟨u,w⟩ := Batch.setup src n
  exact sum p f (q (fun x : Batch.Items n => x.1) u (fun x => x.2) w)

theorem bounded (p : Value src n) (f : S → ℕ → ℕ)
    (q : ∀ {X : Type} {r : X → Data} (g : X → S), Output r (fun x => src (g x)) →
      ∀ j, Value r j → Value r (fun x => f (g x) (j x))) :
    Value src (fun s => ∑ j : Fin (n s), f s j.val) :=
  unarySum p _ (fun g u j => q g u (fun x => (j x).val))

end FccHP.Unary
