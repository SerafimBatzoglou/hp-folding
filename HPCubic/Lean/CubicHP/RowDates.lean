module

public import CubicHP.RowOrder

/-! Inserted dummies lie strictly inside their own intervals.
Restoring the orientation preserves the original color and puts
every slot, including every dummy, on the finite backbone. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit
noncomputable section
open Circle

def tick (w : Word) (i j : Bool) (p : Slot) :=
  start w i j p.rank + 2*p.cost

def date (w : Word) (i j : Bool) (p : Slot) := orient w j (tick w i j p)

def Good (w : Word) (i j : Bool) (p : Slot) :=
  p.rank < minority w ∧ (p.dummy →
    p.rank+1 < minority w ∧ start w i j p.rank + 4 ≤ start w i j (p.rank+1))

variable {w : Word} {i j : Bool} {p q : Slot}

theorem Inside.good (a : Inside (row w i j) p) (b : 0 < minority w) : Good w i j p := by
  obtain ⟨u,v⟩ := a
  rw [Interval.length] at u
  refine ⟨by omega,fun m => ?_⟩
  obtain ⟨l,n⟩ := v m
  rw [Interval.length] at l
  have r := spacing l i j
  have x := start_color (show p.rank < minority w by omega) i j
  have y := start_color (show p.rank+1 < minority w by omega) i j
  have t := mt (short_gap l i j).mpr n
  constructor <;> omega

theorem good {t : Bands.Index} (b : 0 < minority w) (a : p ∈ lists w i t) :
    Good w i t.2.2 p := ((placed_row _ _ _).2 _ a).good b

namespace Good

theorem room (g : Good w i j p) (d : p.dummy) :
    start w i j p.rank + 2 = tick w i j p ∧
    tick w i j p + 2 ≤ start w i j (p.rank+1) := by
  have := (g.2 d).2
  simp only [tick,Slot.cost,d,Bool.toNat_true,Nat.mul_one,true_and]
  omega

theorem cap (g : Good w i j p) : tick w i j p ≤ period w := by
  have upper (r : ℕ) (e : r < minority w) : start w i j r ≤ period w := by
    have := (original (source_lt e j) i).1
    have := period_long w
    unfold start orient
    split <;> omega
  by_cases d : p.dummy
  · exact (Nat.le_add_right _ 2).trans ((g.room d).2.trans (upper _ (g.2 d).1))
  · simpa [tick,Slot.cost,Bool.eq_false_iff.mpr d] using upper _ g.1

theorem restore (g : Good w i j p) : orient w j (date w i j p) = tick w i j p := by
  have := g.cap
  unfold date orient
  split <;> omega

theorem bound (g : Good w i j p) : date w i j p < w.length := by
  have h := (original (source_lt g.1 j) i).1
  have := period_long w
  cases j
  · by_cases d : p.dummy
    · have y := (original (source_lt (g.2 d).1 false) i).1
      have z := (g.room d).2
      change tick w i false p < w.length
      change tick w i false p + 2 ≤ center w i (source w false (p.rank+1)) at z
      omega
    · change center w i (source w false p.rank) + 2*p.cost < w.length
      simpa [Slot.cost,Bool.eq_false_iff.mpr d] using h
  · change period w - (period w - center w i (source w true p.rank) + 2*p.cost) < w.length
    omega

theorem color (g : Good w i j p) : date w i j p % 2 = i.toNat := by
  have h := start_color g.1 i j
  have := period_even w
  have r := g.restore
  have t := g.bound
  have := period_long w
  unfold orient tick at r
  split at r <;> omega

theorem real (g : Good w i j p) (d : p.dummy = false) :
    date w i j p = center w i (source w j p.rank) := by
  have := (original (source_lt g.1 j) i).1
  have := period_long w
  simp only [date,tick,Slot.cost,d,Bool.toNat_false,Nat.mul_zero,Nat.add_zero,start,orient]
  split <;> omega

theorem hydrophobic (g : Good w i j p) (d : p.dummy = false) :
    w[date w i j p]? = some Letter.H := by
  rw [g.real d]
  exact (original (source_lt g.1 j) i).2.2

theorem earlier (g : Good w i j p) (h : Good w i j q) (e : p.key < q.key) :
    tick w i j p < tick w i j q := by
  have l := p.cost_le
  have r := q.cost_le
  unfold Slot.key at e
  by_cases eq : p.rank = q.rank
  · unfold tick; rw [eq]; omega
  have z : p.rank < q.rank := by omega
  by_cases d : p.dummy
  · have b := (g.room d).2
    have a : start w i j (p.rank+1) ≤ start w i j q.rank := by
      rcases Nat.eq_or_lt_of_le (show p.rank+1 ≤ q.rank from z) with m|m
      · rw [m]
      exact (start_lt m h.1 i j).le
    exact lt_of_lt_of_le (by omega : tick w i j p < start w i j q.rank) (Nat.le_add_right _ _)
  · have b := start_lt z h.1 i j
    simpa [tick,Slot.cost,Bool.eq_false_iff.mpr d] using
      (lt_of_lt_of_le b (Nat.le_add_right _ (2*q.cost)))

end Good

def dated (w : Word) (i : Bool) (t : Bands.Index) :=
  Run.order t.2.2 (lists w i t)

theorem chronological (w : Word) (i : Bool) (t : Bands.Index) (b : 0 < minority w) :
    (dated w i t).Pairwise (fun p q => date w i t.2.2 p < date w i t.2.2 q) := by
  have r := (placed_row w i t).1
  have a : (lists w i t).Pairwise (fun p q =>
      orient w t.2.2 (date w i t.2.2 p) < orient w t.2.2 (date w i t.2.2 q)) := by
    apply r.imp_of_mem
    intro p q u v e
    rw [(good b u).restore,(good b v).restore]
    exact (good b u).earlier (good b v) e
  unfold dated Run.order
  split
  next e =>
    rw [List.pairwise_reverse]
    apply a.imp
    intro p q h
    simp only [orient,e,ite_true] at h ⊢
    omega
  next e => simpa only [orient,ite_eq_right e] using a

end
end CubicHP.Ratio.Frontier.Interval.Edit
