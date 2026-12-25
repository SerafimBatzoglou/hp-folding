module

public import SquareFold.DirectedTable
public import SquareFold.FlagBridge

/-! Feed the two directed readings and the insertion products into
the same finite comparison at the integer failure threshold. -/
@[expose] public section
namespace SquareFold.Middle
open Large

structure DirectedLedger (m N L t : ℤ) extends FlagLedger m N L t where
  one : Matrix q₁
  two : Matrix q₂
  firstBound : one.credit ≤ G₁
  secondBound : two.credit ≤ G₂

variable {m N L t W : ℤ}

theorem restricted (p : DirectedLedger m N L t) (low : t < W) (ord : 0 ≤ p.a+p.b) :
    0 ≤ 729-12*j m N L (2*W-1) p.b p.a ∧
    p.u ≤ adjusted (j m N L (2*W-1) p.b p.a) := by
  have minRun : m-p.u ≤ (runPairs p.xs p.ys : ℤ) := by
    have := runs_min p.xs p.ys
    have := p.isolatedX
    have := p.isolatedY
    omega
  have mono := mul_le_mul_of_nonneg_right (show 2*t+1 ≤ 2*W-1 by omega) ord
  apply edge_bound p.marked
  · have h := cancel p.inserts p.markedInserts₁
    unfold j
    linarith only [mono,p.one.half,p.firstBound,h,p.adjustment,minRun]
  have h := cancel p.inserts p.markedInserts₂
  unfold j
  linarith only [mono,p.two.half,p.secondBound,h,p.adjustment,minRun]

theorem directed_score {depth : ℕ}
    (ok : Filters.checked directedTest depth m N L (2*W-1) = true)
    (s : DirectedLedger m N L t) : W ≤ t := by
  by_contra! low
  have Lpos := (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1).2.1
  have bpos := s.cover
  have order := s.order
  have ht : 2*t+1 ≤ 2*W-1 := by omega
  have sum : 0 ≤ s.a+s.b := by omega
  have mono := mul_le_mul_of_nonneg_right ht sum
  have inc : v L (2*W-1) s.b s.a ≤ 4*s.p := by
    unfold v
    linarith only [s.align,s.split,mul_le_mul_of_nonneg_right ht (show 0 ≤ s.a by omega)]
  have align : flags N L (2*W-1) s.b s.a s.u := by
    intro lt
    obtain ⟨i,z,lo,ord,lim,cost⟩ := s.flag lt
    refine ⟨i,z,lo,ord,by linarith only [lim,mono],?_⟩
    unfold v at cost ⊢
    linarith only [cost,mul_le_mul_of_nonneg_right ht (show 0 ≤ s.a by omega)]
  have h : Possible m N L (2*W-1) s.b s.a s.u := by
    have jlim := symmetric s.xs s.ys s.isolatedX s.isolatedY s.marked s.forward s.reverse
      s.adjustment s.inserts s.markedInserts₁ s.markedInserts₂
    refine ⟨?_,by linarith only [inc,s.incident],s.edges⟩
    unfold j
    linarith only [jlim,mono]
  have test := Filters.accepted ok bpos order h (by linarith only [inc,s.incidence])
  obtain ⟨nonneg,hi⟩ := restricted s low sum
  simp only [directedTest,Bool.or_eq_true,decide_eq_true_eq] at test
  rcases test with bad|pass
  · omega
  exact Filters.eliminated hi h.right align pass

end SquareFold.Middle
