module

public import CubicHP.StackRetrieval

/-! Compute the exact ceiling logarithm by measuring the binary predecessor. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open Computability

theorem positive_width (p : PosNum) (i : ℕ) :
    (encodePosNum p).length ≤ i ↔ (p : ℕ) < 2^i := by
  induction p generalizing i with
  | one =>
    cases i with
    | zero => decide
    | succ i =>
      have h := Nat.two_pow_pos i
      simp [encodePosNum,Nat.pow_succ]
      omega
  | bit0 p ih =>
    cases i with
    | zero =>
      have h := PosNum.to_nat_pos p
      simp [encodePosNum]
      omega
    | succ i =>
      simp only [encodePosNum,List.length_cons,Nat.succ_le_succ_iff,ih,Nat.pow_succ]
      simp
      omega
  | bit1 p ih =>
    cases i with
    | zero => simp [encodePosNum]
    | succ i =>
      simp only [encodePosNum,List.length_cons,Nat.succ_le_succ_iff,ih,Nat.pow_succ]
      simp
      omega

theorem width_nat (n i : ℕ) : (encodeNat n).length ≤ i ↔ n < 2^i := by
  have e (v : Num) : (encodeNum v).length ≤ i ↔ (v : ℕ) < 2^i := by
    cases v with
    | zero => exact iff_of_true (Nat.zero_le _) (Nat.two_pow_pos _)
    | pos p => exact positive_width p i
  exact (e _).trans (by rw [Num.to_of_nat])

theorem width_pred (n : ℕ) : (encodeNat (n-1)).length = Nat.clog 2 n := by
  have h (i : ℕ) : (encodeNat (n-1)).length ≤ i ↔ Nat.clog 2 n ≤ i := by
    rw [width_nat,Nat.clog_le_iff_le_pow (by decide)]
    have := Nat.two_pow_pos i
    omega
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

theorem Count.clog {U R : Type} {k : U → R} {x : U → Tape} {n : U → ℕ}
    (h : Count k x n) : Count k x (fun u => Nat.clog 2 (n u)) :=
  (Count.len h.pred.binary).congr fun _ => width_pred _

end CubicHP.Machine.Stack
