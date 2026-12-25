module

public import FccHP.UnaryTest

/-! Implement trial division including the cases zero and one. The predicate tests exactly the primes selected by the protected code. -/
@[expose] public section
namespace FccHP.Unary
open Port (endpoint Fast)
open Program NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N t : ℕ}

theorem trial (p : Value src n) : Test src (fun s => (n s).Prime) := by
  have a := (Test.lt p (constant src 2)).not
  have b := Test.all p (fun s j => ¬ (1 < j ∧ n s % j = 0))
    (fun g u j v => ((Test.lt (constant _ 1) v).and
      (Test.eq ((Column.reindex p g u).mod v) (constant _ 0))).not)
  refine (a.and b).iff ?_
  intro s
  rw [Nat.prime_def_lt']
  constructor
  · rintro ⟨h,z⟩
    refine ⟨by omega,fun j l r e => ?_⟩
    exact z ⟨j,r⟩ ⟨l,Nat.dvd_iff_mod_eq_zero.mp e⟩
  rintro ⟨h,z⟩
  exact ⟨by omega,fun j e => z j.val e.1 j.isLt (Nat.dvd_iff_mod_eq_zero.mpr e.2)⟩

def first (n j : ℕ) :=
  (n < j ∧ j.Prime) ∧ ∀ i : Fin j, ¬(n < i.val ∧ i.val.Prime)

instance (n j : ℕ) : Decidable (first n j) := by unfold first; infer_instance

theorem firstCost (p : Value src n) (q : Value src j) :
    Test src (fun s => first (n s) (j s)) :=
  ((Test.lt p q).and (trial q)).and
    (Test.all q (fun s i => ¬ (n s < i ∧ i.Prime))
      (fun g u _ v => ((Test.lt (Column.reindex p g u) v).and (trial v)).not))

end FccHP.Unary
