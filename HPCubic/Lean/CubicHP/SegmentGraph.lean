module

public import CubicHP.SegmentScores

/-! The three price inequalities cost at most 54 thirds. This includes
the deleted pairs and the debt ceiling of each retained segment. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier
open Bands

structure Supports (P : ℕ) (r : Rows) (ss : List Segment) : Prop where
  few : ss.length ≤ 3
  prices : P ≤ total ss + 18
  expand : ∀ l h i j n, Combined l h i j ss n → n ≤ (r i (l,h,j)).price

def both (r : Row) (l h : Bool) :=
  (r (l,h,false)).price + (r (l,h,true)).price

variable {P : ℕ} {r : Rows} {ss : List Segment}

theorem Supports.score (s : Supports P r ss) (h : Six) (b : Band) (i : Bool) :
    b.factor*P ≤ b.factor*54 +
      (b.high*both (r i) b.large true + b.low*both (r (!i)) b.large false) := by
  obtain ⟨v,⟨a,d,e,f⟩,g⟩ := h.many b i ss
  have high := Nat.mul_le_mul_left b.high (Nat.add_le_add (s.expand _ _ _ _ _ a)
    (s.expand _ _ _ _ _ d))
  have low := Nat.mul_le_mul_left b.low (Nat.add_le_add (s.expand _ _ _ _ _ e)
    (s.expand _ _ _ _ _ f))
  have cost := Nat.mul_le_mul_left b.factor s.prices
  have count := Nat.mul_le_mul_right b.factor s.few
  simp only [Band.credit,both] at g ⊢
  linarith only [high,low,g,cost,count]

theorem Supports.rational (s : Supports P r ss) (h : Six) (b : Band) (i : Bool) :
    b.factor*(P:ℚ) ≤ b.factor*54 +
      (b.high*weight (r i) b.large true + b.low*weight (r (!i)) b.large false) := by
  unfold weight
  exact_mod_cast s.score h b i

theorem Supports.graph (s : Supports P r ss) (h : Six) : Graph P r := by
  constructor
  · intro i
    have a := s.rational h .small i
    norm_num [Band.factor,Band.high,Band.low,Band.large] at a
    linarith only [a]
  · intro i
    have a := s.rational h .middle i
    norm_num [Band.factor,Band.high,Band.low,Band.large] at a
    linarith only [a]
  · intro i
    have a := s.rational h .last i
    norm_num [Band.factor,Band.high,Band.low,Band.large] at a
    linarith only [a]

end CubicHP.Ratio.Frontier
