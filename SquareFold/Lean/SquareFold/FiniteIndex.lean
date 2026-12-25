module

public import SquareFold.FiniteCut

/-! Close the numerical part of a subset of the 292 requests using
only the two general inequalities. No middle drawing is assumed here. -/
@[expose] public section
namespace SquareFold.Middle
open Large

def test (m N L T : ℤ) : Bool :=
  decide (38 ≤ m ∧ 0 < L ∧ 5*T ≤ 7*L ∧ T^2 ≤ 2*N*L) &&
  screen m N L T 5 ((L+1)/2)

def easy (i : Fin 292) : Bool :=
  let m : ℤ := ((entry i).1-1)/2
  let r : ℤ := (entry i).1/2
  let T : ℤ := 2*(entry i).2-1
  test m m r T && test m r m T

theorem count : ((List.finRange 292).filter easy).length = 122 := by decide +kernel

theorem count_hard : ((List.finRange 292).filter (fun i => !easy i)).length = 170 := by
  decide +kernel

theorem not_possible {m N L T b a u : ℤ} (ok : test m N L T = true)
    (lo : L ≤ 2*b) (order : b ≤ a) (h : Possible m N L T b a u) : False := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact screen_excludes ⟨ok.1.1,ok.1.2.1,ok.1.2.2.1,ok.1.2.2.2⟩ order h
    (by omega) (by omega) ok.2

theorem score {m N L W t : ℤ} (ok : test m N L (2*W-1) = true)
    (s : Ledger m N L t) : W ≤ t := by
  by_contra low
  have jlim := symmetric s.xs s.ys s.isolatedX s.isolatedY s.marked s.forward s.reverse
    s.adjustment s.inserts s.markedInserts₁ s.markedInserts₂
  have Lpos := (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1).2.1
  have bpos := s.cover
  have order := s.order
  have ht : 2*t+1 ≤ 2*W-1 := by omega
  apply not_possible (u := s.u) ok s.cover s.order
  refine ⟨?_,?_,s.edges⟩
  · unfold j
    linarith only [jlim,mul_le_mul_of_nonneg_right ht (show 0 ≤ s.a+s.b by omega)]
  unfold v
  linarith only [s.align,s.split,s.incident,
    mul_le_mul_of_nonneg_right ht (show 0 ≤ s.a by omega)]

end SquareFold.Middle
