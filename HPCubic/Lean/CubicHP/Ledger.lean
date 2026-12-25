module

public import CubicHP.RowTotals

/-! Sum the two mixed readings. A positive piece reserves one third of
a price unit. At most one such unit is supplied externally per reading. -/
@[expose] public section
namespace CubicHP.Ratio

namespace Mixed

structure Piece where
  secondary : ℕ
  price : ℕ
  payment : ℕ

def Piece.spare (a : Piece) := if a.payment = 0 then 0 else 1

/-- Input price is in thirds and payment in doubled units. An immediately
preceding zero means there is a loan, so no deficit can be left at zero. -/
def Local (credit : ℕ) (p : Piece) :=
  if p.payment = 0 then 3*p.secondary ≤ p.price + credit
  else 3*p.secondary + 1 ≤ p.price + 10*p.payment

def Accounted (credit : ℕ) : List Piece → Prop
  | [] => True
  | p :: ps => Local credit p ∧ Accounted p.spare ps

def sum (f : Piece → ℕ) (ps : List Piece) := (ps.map f).sum

theorem charge {credit : ℕ} {ps : List Piece} (h : Accounted credit ps) :
    3*sum Piece.secondary ps ≤ sum Piece.price ps + 10*sum Piece.payment ps + credit := by
  induction ps generalizing credit with
  | nil => simp [sum]
  | cons p ps ih =>
    obtain ⟨paid,rest⟩ := h
    have tail := ih rest
    simp only [sum,List.map_cons,List.sum_cons,Piece.spare] at tail ⊢
    unfold Local at paid
    split at paid <;> split at tail <;> omega

/-- The two readings contain k - d secondaries. The walk inequality
is the geometric charge after the clip and the local conflict repairs. -/
structure Drawn (k score d : ℕ) (left right : List Piece) : Prop where
  partition : sum Piece.secondary left + sum Piece.secondary right + d = k
  first : Accounted 1 left
  second : Accounted 1 right
  walk : 3*(k+d) + (sum Piece.payment left + sum Piece.payment right) ≤ 2*(score+2424)

theorem compare {k m c d : ℕ} {left right : List Piece} {a : Bands.Tilings}
    (mixed : Drawn k m d left right)
    (circular : Bands.Circular k c (sum Piece.price left + sum Piece.price right) a) :
    Comparison k m c := by
  apply circular.compare _ mixed.walk
  have := charge mixed.first
  have := charge mixed.second
  have := mixed.partition
  omega

end Mixed

/-- The price in both estimates must come from the very same two readings.
All table, balancing, accounting, final cutoff and small-search deductions
from this premise have been proved. -/
def LayoutPrograms : Prop :=
  ∃ m c : Solver, Cost.Program m ∧ Cost.Program c ∧
    ∀ w, cutoff ≤ minority w → ∃ d left right a,
      Mixed.Drawn (minority w) (m w).score d left right ∧
      Bands.Circular (minority w) (c w).score
        (Mixed.sum Mixed.Piece.price left + Mixed.sum Mixed.Piece.price right) a

theorem layouts_suffice (programs : LayoutPrograms) : Target := by
  obtain ⟨m,c,hm,hc,h⟩ := programs
  apply large_suffices
  refine ⟨m,c,hm,hc,?_⟩
  intro w large
  obtain ⟨_,_,_,_,mixed,circular⟩ := h w large
  exact Mixed.compare mixed circular

end CubicHP.Ratio
