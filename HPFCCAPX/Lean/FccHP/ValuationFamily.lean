module

public import FccHP.ValuationObjective

/-! Construct the threshold plan uniformly from a single value circuit. The gate increase is exactly the bit width plus two. -/
@[expose] public section
namespace FccHP.Valuation
open Verifier Protect
variable {X : Type} {k n t m z i : ℕ} {R : ℚ}

open Threshold

namespace Objective
variable {P : Problem X} {S : Objective t n m} {read : Bits t → X}
  (p : S.Presents P read)

def Presents.plan (r : 1 < R) (k : ℕ) :
    P.Plan R (fun _ : Fin k => t) (fun _ => n+1+m+1) where
  C i := S.testAt P.mode R (P.value P.initial) i.val
  read _ := read
  sound i w h := by
    obtain ⟨ok,q⟩ := (S.test_iff _ r _ _ w).mp h
    obtain ⟨v,e⟩ := p.sound w ok
    exact ⟨v,by rwa [e]⟩
  complete i x h := by
    obtain ⟨w,g,rfl⟩ := p.complete x h.1
    refine ⟨w,(S.test_iff _ r _ _ w).mpr ⟨g,?_⟩⟩
    rw [← (p.sound w g).2]
    exact h.2

variable {b : ℕ} (h : 2 ≤ b) (r : 1 < R)

def Presents.program : Word × ((ℕ → Site) → X) :=
  (p.plan r (count b (level b h R))).program

def limit (t n m : ℕ) (h : 2 ≤ b) (R : ℚ) :=
  max 4 (bound (fun _ : Fin (count b (level b h R)) => t)
    (fun _ => n+1+m+1) (Compare.target 16) (level b h R))

theorem Presents.correct (pos : 0 < t) (base : P.Good b P.initial) :
    let word := (p.program h r).1
    let decode := (p.program h r).2
    word.length ≤ limit t n m h R ∧
    ∀ f : Fold word, P.valid (decode f.coord) = true ∧
      (Allowed f (forward b h R) → P.Good R (decode f.coord)) :=
  (p.plan r _).correct r base (fun _ => pos)

end Objective
end FccHP.Valuation
