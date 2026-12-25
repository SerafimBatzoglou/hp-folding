module

public import SquareHP.Schedule

/-! Exact elapsed times in either traversal direction, read from H indices. -/
@[expose] public section
namespace SquareHP.Rails.Size.Schedule
variable {s : Size} (P : s.Schedule)

def time (t j : ℕ) : ℕ :=
  P.tape.tick (if t < 11 then s.start t + j else s.start (t+1) - (j+1))

theorem read_time (p : Mark s) :
    (Mark.site P.tape p).val.val = P.time p.arm.val p.loc.val := by
  change P.tape.tick (s.start p.arm.val + p.serial.val) = _
  unfold time Mark.serial
  split
  · rfl
  · rw [Fin.val_rev, s.start_succ]
    congr 1
    have := p.loc.isLt
    omega

theorem forward {t j : ℕ} (ht : t < 11) (hj : j+1 < s.width (row t)) :
    P.time t (j+1) = P.time t j + P.intra (row t) j := by
  have h : s.start t + j + 1 < s.start (t+1) := by rw [s.start_succ]; omega
  have e : P.tape.gap (s.start t+j) = P.intra (row t) j := by
    change P.distance (s.start t + j) = _
    rw [P.inside (by omega : t < 21) (by omega) h, ite_eq_left ht, Nat.add_sub_cancel_left]
  simp only [time, ite_eq_left ht, ← Nat.add_assoc, P.tape.next, e]

theorem backward {t j : ℕ} (ht : 11 ≤ t) (h : t < 21) (hj : j+1 < s.width (row t)) :
    P.time t j = P.time t (j+1) + P.intra (row t) j := by
  let i := s.start (t+1) - (j+1+1)
  have u := s.start_succ t
  have lo : s.start t ≤ i := by unfold i; omega
  have hi : i+1 < s.start (t+1) := by unfold i; omega
  have e : P.tape.gap i = P.intra (row t) j := by
    change P.distance i = _
    rw [P.inside h lo hi, ite_eq_right (not_lt.mpr ht)]
    congr 1
    unfold i
    omega
  simp only [time, ite_eq_right (not_lt.mpr ht)]
  rw [show s.start (t+1) - (j+1) = i+1 by unfold i; omega, P.tape.next, e]

/-- Each interval is measured by the sum of its own local step counts. -/
theorem interval {t j n : ℕ} (ht : t < 21) (h : j+n < s.width (row t)) :
    let d := ∑ i ∈ Finset.range n, P.intra (row t) (j+i)
    if t < 11 then P.time t (j+n) = P.time t j + d
    else P.time t j = P.time t (j+n) + d := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a := ih (by omega)
    simp only [Finset.sum_range_succ, ← Nat.add_assoc] at a ⊢
    split
    next hl =>
      rw [ite_eq_left hl] at a
      rw [P.forward (j := j+n) hl h, a]
    next hl =>
      rw [ite_eq_right hl] at a
      have prev := P.backward (j := j+n) (le_of_not_gt hl) ht h
      omega

end SquareHP.Rails.Size.Schedule
