module

public import FccHP.PhysicalBounded

/-! Variable-row addresses equal the origin plus the lengths and separators on strictly preceding rows. -/
@[expose] public section
namespace FccHP.Physical
open Program NPComplete.CookLevin
open Format (Input Data unaries)
open Scan (cell flag)
open Column (reindex Read)
open Scan (Counts site)
open Seven Alphabet ProbeCost
variable {S X : Type} {src a b : S → Data} {i j k n m p g : S → ℕ} {N M K : ℕ} {R : ℚ}
variable {D E : Type} {bits : ℕ} {pos : 0 < bits} {d o : S → ℕ}
variable {P : Source.Problem} {A : Source.Algorithm P}

def before (u : Fin N) (f : Fin N → ℕ) := ∑ j : Fin u.val, f (j.castLE u.isLt.le)

theorem advance_eq (o d : ℕ) (f : Fin N → ℕ) (i : Fin N) :
    FccHP.advance d o f i = o + before i f + i.val*d := by
  induction N generalizing o with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp [FccHP.advance,before]
    | succ i =>
      rw [FccHP.advance,Fin.cases_succ,ih]
      have e : before i.succ f = f 0 + before i (fun j => f j.succ) := by
        simp only [before,Fin.val_succ]
        rw [Fin.sum_univ_succ]
        rfl
      rw [e,Fin.val_succ,Nat.succ_mul]
      omega

theorem start (f : ∀ s, Fin (n s) → ℕ) (a : Read src n f) (b : Value src o)
    (w : Value src d) (u : ∀ s, Fin (n s)) (v : Value src (fun s => (u s).val)) :
    Value src (fun s => FccHP.advance (d s) (o s) (f s) (u s)) := by
  have r : Value src (fun s => before (u s) (f s)) := by
    refine tally v (row (fun s j => f s (j.castLE (u s).isLt.le)) ?_)
    intro X z g h j t
    exact a.atRow g h (fun x => (j x).castLE (u (g x)).isLt.le) t
  exact ((b.add r).add (v.mul w)).congr fun s => (advance_eq _ _ _ _).symm
end FccHP.Physical
