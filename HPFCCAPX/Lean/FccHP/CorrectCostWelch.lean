module

public import FccHP.CorrectCostSplit

/-! Generate both kinds of rows in the first solve. The normalization is the last denominator coordinate. -/
@[expose] public section
namespace FccHP.CorrectCost
open Program NPComplete.CookLevin
open Format (Input Data unaries)
open Scan (cell flag)
open Column (reindex Read)
open Scan (Counts site)
open Protect ProbeCost
open Physical (Rows Holds holds every le)
variable {S X : Type} {src a b : S → Data} {i j k t n m p g : S → ℕ} {N M K : ℕ} {R : ℚ}
variable {D E : Type} {bits : ℕ} {pos : 0 < bits} {d o : S → ℕ}
variable {P : Source.Problem} {A : Source.Algorithm P}

variable {e : S → ℕ} {z y : ∀ s, F (t s)}
abbrev index (t e : ℕ) : Fin ((t+e)+(e+1)) ≃ Unknown t e := finSumFinEquiv.symm

theorem normalize (h : Value src t) (b : Value src e) :
    Line src (fun s => index (t s) (e s)) (fun s => normalization (F (t s)) (t s) (e s)) := by
  refine ⟨one _ _,combine (h.add b)
    (fun s => (normalization (F (t s)) (t s) (e s)).coeff) ?_ ?_⟩
  · constructor
    intro X w g u j v
    exact (zero w (fun x => t (g x))).congr fun x => by simp [normalization]
  constructor
  intro X w g u j v
  have k := Physical.equal (u := j) (v := fun x => Fin.last (e (g x))) v (reindex b g u)
  refine (choose k (one w (fun x => t (g x))) (zero _ _)).congr ?_
  intro x
  simp [normalization]

theorem powers (h : Value src t) (p : Elem src z) (n : S → ℕ) :
    Arr src (fun s (j : Fin (n s)) => z s ^ j.val) :=
  ⟨fun g u _ v => (p.pull g u).pow (reindex h g u) v⟩

theorem equationCost (h : Value src t) (b : Value src e) (p : Elem src z) (a : Elem src y) :
    Line src (fun s => index (t s) (e s)) (fun s => equation (t s) (e s) (z s) (y s)) := by
  refine ⟨zero _ _,combine (h.add b)
    (fun s => (equation (t s) (e s) (z s) (y s)).coeff)
    (powers h p (fun s => t s+e s)) ?_⟩
  refine neg (u := fun s (j : Fin (e s+1)) => y s * z s^j.val) h ⟨?_⟩
  intro X w g u j v
  have m := reindex h g u
  exact (a.pull g u).mul ((p.pull g u).pow m v) m
end FccHP.CorrectCost
