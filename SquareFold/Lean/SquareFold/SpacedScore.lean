module

public import SquareFold.SpacedMarks
public import SquareFold.CenterPrice
public import SquareFold.SpacedTable
public import SquareFold.MatrixScore

/-! Apply the separated-mark estimate to one of the two actual
readings. No guess as to which reading has more incidences is needed. -/
@[expose] public section
namespace SquareFold.Middle
open Large

variable {m N L t W : ℤ} {s : Ledger m N L t}

def Spaced (s : Ledger m N L t) : Prop :=
  s.b < s.a → ∀ P : ℤ, 6 ≤ P → 8*P ≤ v L (2*t+1) s.b s.a+7 →
    5*P^2-18*P ≤ 6*s.G₁ ∨ 5*P^2-18*P ≤ 6*s.G₂

theorem both_credits (low : t < W) (pos : 0 < L) (s : Ledger m N L t) :
    let J := j m N L (2*W-1) s.b s.a
    2*s.G₁ ≤ 12*s.u-3*J ∧ 2*s.G₂ ≤ 12*s.u-3*J := by
  have minRun : m-s.u ≤ (runPairs s.xs s.ys : ℤ) := by
    have := runs_min s.xs s.ys
    have := s.isolatedX
    have := s.isolatedY
    omega
  have := s.cover
  have := s.order
  have mono := mul_le_mul_of_nonneg_right (show 2*t+1 ≤ 2*W-1 by omega)
    (show 0 ≤ s.a+s.b by omega)
  dsimp only [j]
  constructor
  · linarith only [mono,cancel s.inserts s.markedInserts₁,s.adjustment,minRun]
  linarith only [mono,cancel s.inserts s.markedInserts₂,s.adjustment,minRun]

theorem spaced_score {depth : ℕ}
    (ok : Filters.checked spacedTest depth m N L (2*W-1) = true)
    (mat : Both s) (cen : Spaced s) : W ≤ t := by
  by_contra! low
  have pos := (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1).2.1
  have r := mat.failure low pos
  have test := Filters.accepted ok s.cover s.order r.possible r.bound
  have := r.joint
  have := r.cap
  have := r.possible.right
  simp only [spacedTest,matrixTest,Bool.or_eq_true,decide_eq_true_eq] at test
  rcases test with bad|⟨lt,ge,high⟩
  · omega
  have mono : v L (2*W-1) s.b s.a ≤ v L (2*t+1) s.b s.a := by
    have := s.cover
    unfold v
    linarith only [mul_le_mul_of_nonneg_right (show 2*t+1 ≤ 2*W-1 by omega)
      (show 0 ≤ s.a by omega)]
  have gain := cen lt _ ge (by omega)
  obtain ⟨u,v⟩ := both_credits low pos s
  omega

end SquareFold.Middle

namespace SquareFold.Units
open SquareHP

def RealIncidence {w : Word} (s t : Finset (Idx w)) (v : ℤ) : Prop :=
  units t < units s → directedCost s t v ≤ 4*((edges (centers s) t).card:ℤ)

theorem Products.spaced {w : Word} {s t : Finset (Idx w)} {v m : ℤ}
    (h : Products s t v) (ord : units t ≤ units s)
    (ms : m ≤ s.card) (mt : m ≤ t.card) (c : RealIncidence s t v) :
    Middle.Spaced (h.ledger ord ms mt) := by
  intro lt P lo val
  have e := c (Int.ofNat_lt.mp lt)
  change 8*P ≤ directedCost s t v+7 at val
  have sum := edge_count (SquareFold.Units.centers s) t
  by_cases a : P ≤ (marks (X false (SquareFold.Units.centers s)) (Y false t)).card
  · exact .inl (center_credit false s t lo a)
  exact .inr (center_credit true s t lo (by omega))

end SquareFold.Units
