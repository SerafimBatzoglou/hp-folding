module

public import SquareFold.DozenFinish
public import SquareFold.TriangleCases

/-! Combine the two sides of the odd-budget and triangle tests.
The triangle kernel result is an explicit argument. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Middle

def afterNinety (i : Fin 292) :=
  afterDozen i && decide (i ≠ 10)

theorem ninety_list :
    ((List.finRange 292).filter afterNinety).map Fin.val =
      [0,1,3] := by decide +kernel

theorem afterNinety_count :
    ((List.finRange 292).filter afterNinety).length = 3 ∧
    ((List.finRange 292).filter fun i => !afterNinety i).length = 289 := by decide +kernel

theorem ninety_limits : (List.finRange 292).all (fun i =>
    !afterNinety i || decide ((entry i).1 ≠ 90)) = true := by decide +kernel

theorem ninety_target {i : Fin 292} (eq : (entry i).1 = 90) : afterNinety i = false := by
  have h := List.all_eq_true.mp ninety_limits i (List.mem_finRange i)
  simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
  exact h.resolve_right (by omega)

end Middle

namespace Plans
variable {p : Plans} {w : Word} {i : Fin 292}

theorem WithDozens.ninety_earned (a : p.WithDozens)
    (checked : SquareFold.Middle.TriangleScan.test 10 = true)
    (ok : SquareFold.Middle.afterNinety i = false) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  cases e : SquareFold.Middle.afterDozen i with
  | false => exact a.dozen_earned e fit
  | true =>
    apply a.toWithWideArcs.triangle_paid _ fit
    have h : i = 10 := by
      simpa only [SquareFold.Middle.afterNinety,e,Bool.true_and,decide_eq_false_iff_not,not_not] using ok
    subst i
    exact checked

def AfterNinety (p : Plans) : Prop :=
  ∀ i, SquareFold.Middle.afterNinety i = true →
    ∀ w, (entry i).1 ≤ cap w →
      (special (entry i).1 → twoEnds w ∧ selected w (entry i).1 = hs w) →
      (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1)

end Plans

def CoveredNinety (w : Word) : Prop := CoveredDozen w ∨ 90 ≤ budget w ∧ budget w ≤ 92

theorem ninety_budget {w : Word} {i : Fin 292}
    (eq : entry i = (request (budget w),target (budget w)))
    (high : 90 ≤ budget w ∧ budget w ≤ 92) : Middle.afterNinety i = false := by
  apply Middle.ninety_target
  rw [eq]
  rcases (show budget w = 90 ∨ budget w = 91 ∨ budget w = 92 by omega) with e|e|e <;> rw [e] <;> decide

end SquareFold
