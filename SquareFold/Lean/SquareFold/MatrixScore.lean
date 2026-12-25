module

public import SquareFold.MatrixTable
public import SquareFold.Products

/-! The two half-credit inequalities are available before proving
any additional flag savings. -/
@[expose] public section
namespace SquareFold.Middle
open Large

variable {m N L t W : ℤ}

structure Both (s : Ledger m N L t) : Prop where
  incidence : s.p ≤ L
  first : s.q₁^2-3*s.q₁ ≤ 2*s.G₁
  second : s.q₂^2-3*s.q₂ ≤ 2*s.G₂

structure Failure (s : Ledger m N L t) (T : ℤ) : Prop where
  possible : Possible m N L T s.b s.a s.u
  bound : v L T s.b s.a ≤ 4*L
  joint : 0 ≤ 729-12*j m N L T s.b s.a
  cap : s.u ≤ adjusted (j m N L T s.b s.a)

theorem Both.failure {s : Ledger m N L t} (mat : Both s)
    (low : t < W) (pos : 0 < L) : Failure s (2*W-1) := by
  have minRun : m-s.u ≤ (runPairs s.xs s.ys : ℤ) := by
    have := runs_min s.xs s.ys
    have := s.isolatedX
    have := s.isolatedY
    omega
  have bpos := s.cover
  have ord := s.order
  have ht : 2*t+1 ≤ 2*W-1 := by omega
  have mono := mul_le_mul_of_nonneg_right ht (show 0 ≤ s.a+s.b by omega)
  have inc : v L (2*W-1) s.b s.a ≤ 4*s.p := by
    unfold v
    linarith only [s.align,s.split,mul_le_mul_of_nonneg_right ht (show 0 ≤ s.a by omega)]
  have jlim := symmetric s.xs s.ys s.isolatedX s.isolatedY s.marked s.forward s.reverse
    s.adjustment s.inserts s.markedInserts₁ s.markedInserts₂
  have h : Possible m N L (2*W-1) s.b s.a s.u := by
    refine ⟨?_,by linarith only [inc,s.incident],s.edges⟩
    unfold j
    linarith only [jlim,mono]
  have u : 0 ≤ 729-12*j m N L (2*W-1) s.b s.a ∧
      s.u ≤ adjusted (j m N L (2*W-1) s.b s.a) := by
    apply edge_bound s.marked
    · have eq := cancel s.inserts s.markedInserts₁
      unfold j
      linarith only [mono,mat.first,eq,s.adjustment,minRun]
    have eq := cancel s.inserts s.markedInserts₂
    unfold j
    linarith only [mono,mat.second,eq,s.adjustment,minRun]
  exact ⟨h,by linarith only [inc,mat.incidence],u.1,u.2⟩

theorem matrix_score {s : Ledger m N L t} {depth : ℕ}
    (ok : Filters.checked matrixTest depth m N L (2*W-1) = true) (mat : Both s) :
    W ≤ t := by
  by_contra! low
  have r := mat.failure low (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1).2.1
  have test := Filters.accepted ok s.cover s.order r.possible r.bound
  simp only [matrixTest,decide_eq_true_eq] at test
  have := r.joint
  have := r.cap
  have := r.possible.right
  omega

end SquareFold.Middle

namespace SquareFold.Units.Products
open SquareHP
variable {w : Word} {s t : Finset (Idx w)} {v m : ℤ}

theorem both (h : Products s t v) (ord : units t ≤ units s)
    (ms : m ≤ s.card) (mt : m ≤ t.card) : Middle.Both (h.ledger ord ms mt) :=
  ⟨min_le_right _ _,(matrix (X false s) (Y false t)).half,(matrix (X true s) (Y true t)).half⟩

end SquareFold.Units.Products
