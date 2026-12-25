module

public import CubicHP.TrackPhysical

/-! Read the actual finite input word throughout a positive block.
Restrict its bonus sum to the surviving, billable marker offsets. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit.Job
open Circle Slide Finset
noncomputable section

private theorem index_eq {P s e x y a b u v k j : ℕ} {rev : Bool}
    (t : a+j ≤ b) (cap : b ≤ P) (dt : u+j ≤ v)
    (l : (if rev then P-a else a) < P) (r : (if rev then P-b else b) < P)
    (cx : s ≤ x ∧ x ≤ e ∧ x < P ∧ u = if rev then e-x else x-s)
    (cy : s ≤ y ∧ y ≤ e ∧ y < P ∧ v = if rev then e-y else y-s)
    (rx : k+x = (if rev then P-a else a) ∨ k+x = (if rev then P-a else a)+P) :
    (k + (s + Scene.read rev (e-s) (u+j))) % P = if rev then P-(a+j) else a+j := by
  have lt : (if rev then P-(a+j) else a+j) < P := by
    cases rev <;> simp only [Bool.false_eq_true,↓reduceIte] at l r ⊢ <;> omega
  have eq : k + (s + Scene.read rev (e-s) (u+j)) = (if rev then P-(a+j) else a+j) ∨
      k + (s + Scene.read rev (e-s) (u+j)) = (if rev then P-(a+j) else a+j)+P := by
    cases rev <;> simp only [Scene.read,Bool.false_eq_true,↓reduceIte] at cx cy rx ⊢ <;> omega
  rcases eq with h|h
  · rw [h,Nat.mod_eq_of_lt lt]
  rw [h,Nat.add_mod_right,Nat.mod_eq_of_lt lt]

def billAt (d : Job) (i : ℕ) :=
  if 0 < d.a+i ∧ d.a+i+3 < d.n then (d.mark (d.a+i)).bonus else 0

theorem bill_sum (d : Job) (j : ℕ) :
    d.whole.due (d.a+j) = d.whole.due d.a + ∑ i ∈ range j, d.billAt i := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc,sum_range_succ,← Nat.add_assoc,← ih]
    exact d.c.bill_step d.o d.b (d.a+j)

namespace Live
variable {d : Job} {j : ℕ} (h : d.Live)
include h

theorem hydro (l : j ≤ d.localBoard.duration) :
    d.localBoard.H j ↔ d.w[orient d.w d.rev (d.tickAt d.a+j)]? = some Letter.H := by
  obtain ⟨x,z⟩ := h.endpoints
  have g := h.ordinary (x.trans z)
  have p := h.ordinary z
  have a : d.tickAt d.a+j ≤ d.tickAt d.z := by have := h.duration; omega
  have u : d.whole.time d.a+j ≤ d.whole.time d.z := by
    have s : d.localBoard.duration = d.whole.time d.z - d.whole.time d.a :=
      d.whole.part_length x.le
    have e : d.whole.time d.a < d.whole.time d.z :=
      (chosen_ok h.use).elapsed_lt d.o d.b x z
    omega
  have b : d.w.length < period d.w := by have := period_long d.w; omega
  have v : (d.c.zero d.w + (d.startTime + Scene.read d.rev (d.stopTime-d.startTime)
      (d.whole.time d.a+j))) % period d.w = orient d.w d.rev (d.tickAt d.a+j) :=
    index_eq (k := d.c.zero d.w) (rev := d.rev) a p.cap u
      (g.bound.trans b) (p.bound.trans b)
      (h.clock (x.trans z)) (h.clock z) (h.lift (x.trans z))
  rw [← v]
  rfl

theorem charge : d.localBoard.charge = ∑ i ∈ range d.width, d.billAt i := by
  have e := d.bill_sum d.width
  rw [h.add_width] at e
  change (d.whole.part d.a d.z).charge = _
  rw [Slide.Board.part_charge _ h.endpoints.1.le,e,Nat.add_sub_cancel_left]

end Live
end
end CubicHP.Ratio.Frontier.Interval.Edit.Job
