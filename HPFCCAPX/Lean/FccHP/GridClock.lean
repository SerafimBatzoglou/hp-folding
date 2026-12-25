module

public import FccHP.GridTrace
public import FccHP.PacketStream

/-! Gaps at nonnegative markers follow the literal cyclic clock.
On the unused left tail repeat the width just before marker zero. -/
@[expose] public section
namespace FccHP.Stack
open Route Seven Alphabet
variable {bits : ℕ} {pos : 0 < bits}
  {p d s t n e : ℕ} {u v a b c z : ℤ} {xs ys : List (Tag (period bits))}

def marker (pos : 0 < bits) : ℕ → ℤ
  | 0 => 0
  | i+1 => marker pos i + (seven bits pos).half (tick bits pos i)

def axisX (pos : 0 < bits) (i : ℤ) :=
  if i < 0 then i * (seven bits pos).half (tick bits pos 0).flip
  else marker pos i.toNat

@[simp] theorem axisX_nat (pos : 0 < bits) (i : ℕ) : axisX pos i = marker pos i := by
  simp [axisX]

theorem axis_gap (pos : 0 < bits) (i : ℤ) :
    ∃ j : Fin (period bits),
      axisX pos (i+1) - axisX pos i = (seven bits pos).width j := by
  by_cases neg : i < 0
  · refine ⟨(tick bits pos 0).flip.label,?_⟩
    have before : ∀ x : ℤ, x ≤ 0 → axisX pos x =
        x * (seven bits pos).half (tick bits pos 0).flip := by
      intro x le
      rcases le.eq_or_lt with rfl|lt
      · simp [axisX,marker]
      · exact ite_eq_left lt
    rw [before _ (by omega),before _ neg.le,add_mul,one_mul,add_sub_cancel_left]
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ i)
    refine ⟨(tick bits pos n).label,?_⟩
    rw [← Nat.cast_succ,axisX_nat,axisX_nat,marker,add_sub_cancel_left]

def board (pos : 0 < bits) : Grid where
  atX := axisX pos
  gap i := by
    obtain ⟨j,e⟩ := axis_gap pos i
    have := (seven bits pos).lower j
    have := (seven bits pos).large
    omega

theorem fits_tick (pos : 0 < bits) (i : ℕ) (u v : ℤ) :
    ((board pos).visit i u v).Fits (seven bits pos) (tick bits pos i) := by
  constructor
  · change axisX pos i - axisX pos (i-1) = _
    cases i with
    | zero => simp [axisX,marker]
    | succ i =>
      rw [Nat.cast_succ,add_sub_cancel_right,axisX_nat,← Nat.cast_succ,axisX_nat,
        marker,add_sub_cancel_left]
      have h : (tick bits pos i).Follows (tick bits pos (i+1)) :=
        Tag.follows_iff.mpr (.inl (tick_next _).symm)
      exact congrArg (fun j => ((seven bits pos).width j : ℤ)) h
  · change axisX pos (i+1) - axisX pos i = _
    rw [← Nat.cast_succ,axisX_nat,axisX_nat,marker,add_sub_cancel_left]

end FccHP.Stack
