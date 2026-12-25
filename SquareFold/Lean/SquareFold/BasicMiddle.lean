module

public import SquareFold.JointCoverage
public import SquareFold.MatrixScore

/-! Supply the additional flag comparison only on the 36 middle
entries where it can still be needed after the two matrix estimates. -/
@[expose] public section
namespace SquareFold.Plans
open SquareHP SquareFold.Units
open SquareFold.Middle (basic finer matrices needsFlag)

variable {p : Plans} {w : Word} {i : Fin 292}

theorem Basic.matrix_paid (a : p.Basic) (ok : matrices i = true) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  by_contra! short
  obtain ⟨⟨prd⟩,_⟩ := a.obligation (.mid i (SquareFold.Middle.matrix_group ok) w fit short)
  obtain ⟨ord,ms,mt,pop⟩ := chosen fit
  have test := SquareFold.Middle.chosen fit pop (SquareFold.Middle.matrix_checked ok)
  have bound := SquareFold.Middle.matrix_score test
    (prd.both ord (Int.ofNat_le.mpr ms) (Int.ofNat_le.mpr mt))
  have := (SquareFold.Middle.entry_bounds i).2
  unfold score at bound
  omega

theorem Basic.paid (a : p.Basic) (ok : basic i = true) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ SquareFold.paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  rcases Bool.or_eq_true_iff.mp ok with h|h
  · exact a.easy h fit
  exact a.matrix_paid h fit

def FlagCases (p : Plans) : Prop :=
  ∀ i, needsFlag i = true → ∀ w, (entry i).1 ≤ cap w →
    let c := (entry i).1
    let f := p.middle w c
    paid f (selected w c) < (entry i).2 → Flag (arms w c).1 (arms w c).2 (score c f)

theorem Basic.middle (a : p.Basic) (flags : p.FlagCases) (detail : p.Finer) : p.Middle := by
  intro i w fit special
  cases g : finer i with
  | true => exact detail i g w fit special
  | false =>
    cases h : basic i with
    | true => exact a.paid h fit
    | false =>
      by_contra! short
      have f := flags i (by simp [needsFlag,g,h]) w fit short
      have p0 := a.obligation (.mid i g w fit short)
      exact short.not_ge (at_entry fit _ g ⟨p0.1,fun _ => f⟩)

end SquareFold.Plans
