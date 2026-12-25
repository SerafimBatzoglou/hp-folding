module

public import FccHP.RepeatCostScan

/-! All copy weights are constants for fixed precision. Match the quotient plus one even at zero or exact divisibility. -/
@[expose] public section
namespace FccHP.RepeatCost
open Port (endpoint Fast)
open Program NPComplete.CookLevin Tripartite Graded
open Format (Input)
open Column (reindex Read Family)
open Scan (cell flag)
open Iterate (Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {v l : S → ℕ} {T W : ℕ} {R : ℚ}
variable {g t : S → Fin K → ℕ} {H : ∀ s i, Tripartite (Fin (t s i)) (g s i)}

abbrev Array (src : S → Data) (g : S → Fin K → ℕ) :=
  ∀ i, Value src (fun s => g s i)

variable (r : ℕ)

theorem cost (p : Array src g) :
    Value src (fun s => budget r (g s)) :=
  (constant _ (2^(2*r))).add (Program.sum (fun i : Fin K => fun s => weightDen r i.val * g s i)
    (fun i => (constant _ _).mul (p i)))

theorem copiesCost (p : Array src g) : Array src (fun s => copies r (g s)) :=
  fun i => ((cost r p).div ((constant _ _).mul (p i))).add (constant _ 1)

theorem offsetCost (a : Array src g) (b : Array src t) (i : Fin K) :
    Value src (fun s => offset (fun j => copies r (g s) j * t s j) i) := by
  apply Program.sum (fun j : Fin K => fun s => if j < i then copies r (g s) j * t s j else 0)
  intro j
  by_cases h : j < i
  · simp only [ite_eq_left h]
    exact (copiesCost r a j).mul (b j)
  simp only [ite_eq_right h]
  exact constant _ _

theorem populationCost (a : Array src g) (b : Array src t) :
    Value src (fun s => population r (g s) (t s)) :=
  Program.sum (fun j s => copies r (g s) j * t s j) (fun j => (copiesCost r a j).mul (b j))

theorem totalCost (a : Array src g) : Value src (fun s => total r (g s)) :=
  populationCost r a a

end FccHP.RepeatCost
