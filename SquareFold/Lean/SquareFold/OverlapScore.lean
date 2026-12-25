module

public import SquareFold.OverlapTable
public import SquareFold.OverlapIsolation

/-! Tighten the quadratic cutoff before using the flag test. -/
@[expose] public section
namespace SquareFold.Middle
open Large

variable {m N L t W : ℤ} {s : Ledger m N L t}

def Overlap (s : Ledger m N L t) : Prop :=
  let r := 6*(s.u+(runPairs s.xs s.ys:ℤ)-m)+9
  s.q₁^2 ≤ 2*s.G₁+r ∧ s.q₂^2 ≤ 2*s.G₂+r

theorem tightened (low : t < W) (pos : 0 < L) (e : Overlap s) :
    (s.u-24)^2 ≤ 612-12*j m N L (2*W-1) s.b s.a := by
  have := s.cover
  have := s.order
  have mono := mul_le_mul_of_nonneg_right (show 2*t+1 ≤ 2*W-1 by omega)
    (show 0 ≤ s.a+s.b by omega)
  obtain ⟨l,r⟩ := e
  have a : s.q₁^2+s.q₂^2 ≤ 24*s.u-6*j m N L (2*W-1) s.b s.a+18 := by
    unfold j
    linarith only [mono,l,r,cancel s.inserts s.markedInserts₁,
      cancel s.inserts s.markedInserts₂,s.adjustment]
  rw [← s.marked] at a ⊢
  linarith only [a,sq_nonneg (s.q₁-s.q₂)]

theorem overlap_score {depth : ℕ}
    (ok : Filters.checked overlapTest depth m N L (2*W-1) = true)
    (mat : Both s) (e : Overlap s) (f : flags N L (2*t+1) s.b s.a s.u) : W ≤ t := by
  by_contra! low
  have pos := (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1).2.1
  have r := mat.failure low pos
  have test := Filters.accepted ok s.cover s.order r.possible r.bound
  have z := tightened low pos e
  have cap : s.u ≤ corrected (j m N L (2*W-1) s.b s.a) :=
    le_min r.cap (by have := lower_root z; omega)
  have := s.cover
  have := s.order
  have ht : 2*t+1 ≤ 2*W-1 := by omega
  have mono := mul_le_mul_of_nonneg_right ht (show 0 ≤ s.a+s.b by omega)
  have align : flags N L (2*W-1) s.b s.a s.u := by
    intro lt
    obtain ⟨i,g,l,o,b,c⟩ := f lt
    refine ⟨i,g,l,o,by linarith only [b,mono],?_⟩
    unfold v at c ⊢
    linarith only [c,mul_le_mul_of_nonneg_right ht (show 0 ≤ s.a by omega)]
  simp only [overlapTest,Bool.or_eq_true,decide_eq_true_eq] at test
  rcases test with bad|pass
  · linarith only [bad,z,sq_nonneg (s.u-24)]
  exact Filters.eliminated cap r.possible.right align pass

end SquareFold.Middle

namespace SquareFold.Units
open SquareHP

theorem Products.overlap_bound {w : Word} {s t : Finset (Idx w)} {v m : ℤ}
    (h : Products s t v) (ord : units t ≤ units s)
    (ms : m ≤ s.card) (mt : m ≤ t.card) : Middle.Overlap (h.ledger ord ms mt) := by
  have z := Large.runs_min h.xs h.ys
  have a := h.totalX
  have b := h.totalY
  have bound (u : Bool) :
      ((marks (X u s) (Y u t)).card:ℤ)^2 ≤ 2*cost s t u +
        (6*((edges s t).card+(Large.runPairs h.xs h.ys:ℤ)-m)+9) := by
    obtain ⟨l,r⟩ := isolated_credit u s t
    omega
  exact ⟨bound false,bound true⟩

end SquareFold.Units
