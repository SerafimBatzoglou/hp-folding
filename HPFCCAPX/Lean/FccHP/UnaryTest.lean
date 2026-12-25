module

public import FccHP.UnarySum

/-! Logical operations and bounded universal tests on unary machine outputs. -/
@[expose] public section
namespace FccHP.Unary
open Port (endpoint Fast)
open Program NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N t : ℕ}

def Test (src : S → Data) (P : S → Prop) [DecidablePred P] :=
  Value src (fun s => flag (P s))

variable {P Q : S → Prop} [DecidablePred P] [DecidablePred Q]

theorem Test.iff (p : Test src P) (e : ∀ s, P s ↔ Q s) : Test src Q := by
  unfold Test at p
  exact p.congr fun s => by simp only [flag,e s]

theorem Test.and (p : Test src P) (q : Test src Q) :
    Test src (fun s => P s ∧ Q s) := by
  unfold Test at p q
  exact (p.mul q).congr fun s => by by_cases h : P s <;> simp [flag,h]

theorem Test.not (p : Test src P) :
    Test src (fun s => ¬ P s) := by
  unfold Test at p
  exact ((constant src 1).sub p).congr fun s => by by_cases h : P s <;> simp [flag,h]

theorem Test.eq (p : Value src i) (q : Value src j) :
    Test src (fun s => i s = j s) := p.eq q

theorem Test.lt (p : Value src i) (q : Value src j) :
    Test src (fun s => i s < j s) := p.lt q

theorem Test.all (p : Value src n) (f : S → ℕ → Prop) [∀ s, DecidablePred (f s)]
    (q : ∀ {X : Type} {r : X → Data} (g : X → S), Output r (fun x => src (g x)) →
      ∀ j, Value r j → Test r (fun x => f (g x) (j x))) :
    Test src (fun s => ∀ j : Fin (n s), f s j.val) := by
  have a := bounded p (fun s j => flag (¬ f s j)) (fun g u j v => (q g u j v).not)
  refine (Test.eq a (constant src 0)).iff ?_
  intro s
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp [flag]

end FccHP.Unary
