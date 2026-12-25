module

public import CubicHP.RetainTime

/-! The first minimum of the even-minus-odd walk and the forward
unwrapping of the padded backbone. -/
@[expose] public section
namespace CubicHP.Ratio
noncomputable section

theorem Search.last_win (f : ℕ → ℕ) {i n : ℕ} (h : i < n)
    (best : f (winner f n) ≤ f i) : i ≤ winner f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [winner] at best ⊢
    split
    · omega
    rename_i l
    rw [ite_eq_right l] at best
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with a|rfl
    · exact ih a best
    · omega

theorem tally.add (q : ℕ → Prop) (i j : ℕ) :
    tally q (i+j) = tally q i + tally (fun t => q (i+t)) j := by
  induction j with
  | zero => simp
  | succ j ih => rw [← Nat.add_assoc,tally.step,ih,tally.step _ j,Nat.add_assoc]

theorem tally.reverse (q : ℕ → Prop) (n : ℕ) :
    tally (fun j => q (n-1-j)) n = tally q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_comm n 1,tally.add,tally.step _ 0,Nat.add_comm 1 n,tally.step q n]
    have t : tally (fun j => q (n+1-1-(1+j))) n = tally q n :=
      (tally.congr fun i _ => by rw [show n+1-1-(1+i) = n-1-i by omega]).trans ih
    rw [t,tally.zero,Nat.zero_add,Nat.sub_zero,Nat.add_sub_cancel,Nat.add_comm]

theorem tally.range_rev (q : ℕ → Prop) {n i : ℕ} (h : i ≤ n) :
    tally q (n-i) + tally (fun j => q (n-1-j)) i = tally q n := by
  have a : tally (fun j => q (n-1-j)) i = tally (fun j => q (n-i+j)) i := by
    refine (tally.congr ?_).trans (tally.reverse (fun j => q (n-i+j)) i)
    intro j hj
    rw [show n-i+(i-1-j) = n-1-j by omega]
  rw [a,← tally.add,Nat.sub_add_cancel h]

theorem tally.parities (t : ℕ → ℕ) (n : ℕ) :
    tally (fun i => t i % 2 = 0) n + tally (fun i => t i % 2 = 1) n = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [tally.step,tally.step]
    split_ifs <;> omega

namespace Circle
open Retain

def size (w : Word) := 2 * minority w
def period (w : Word) := w.length + 2 + w.length % 2
def evenCount (w : Word) := tally (fun i => stamp w i % 2 = 0)
def depth (w : Word) (i : ℕ) := size w + i - 2 * evenCount w i
def pivot (w : Word) :=
  size w - Search.winner (fun i => depth w (size w-i)) (size w+1)

variable {w : Word} {i j : ℕ}

theorem period_even (w : Word) : period w % 2 = 0 := by unfold period; omega
theorem period_long (w : Word) : w.length + 2 ≤ period w := by unfold period; omega

theorem pivot_le (w : Word) : pivot w ≤ size w := Nat.sub_le _ _

theorem best (h : i ≤ size w) : depth w i ≤ depth w (pivot w) := by
  have a := Search.wins (fun t => depth w (size w-t))
    (show size w-i < size w+1 by omega)
  rwa [show size w-(size w-i) = i by omega] at a

theorem first (h : i ≤ size w) (e : depth w (pivot w) ≤ depth w i) : pivot w ≤ i := by
  have a := Search.last_win (fun t => depth w (size w-t))
    (show size w-i < size w+1 by omega) (by
      rwa [show size w-(size w-i) = i by omega])
  unfold pivot
  omega

theorem total (w : Word) : evenCount w (size w) = minority w :=
  Retain.balance (by decide) w

theorem pivot_lt (h : 0 < size w) : pivot w < size w := by
  have a := pivot_le w
  by_contra! e
  have t : depth w (pivot w) ≤ depth w 0 := by
    rw [show pivot w = size w by omega,depth,total,depth]
    unfold size evenCount
    rw [tally.zero]
    omega
  have := first (Nat.zero_le _) t
  omega

theorem min_height (h : i ≤ size w) :
    2 * evenCount w (pivot w) + i ≤ 2 * evenCount w i + pivot w := by
  have a := best h
  have b := tally.bound (fun j => stamp w j % 2 = 0) (pivot w)
  have := pivot_le w
  unfold depth evenCount at *
  omega

def rank (w : Word) (i : ℕ) :=
  if pivot w + i < size w then pivot w + i else pivot w + i - size w

def forward (w : Word) (i : ℕ) :=
  stamp w (rank w i) + if pivot w + i < size w then 0 else period w

theorem rank_lt (h : i < size w) : rank w i < size w := by
  have := pivot_le w
  unfold rank
  split <;> omega

theorem rank_onto (h : j < size w) : ∃ i < size w, rank w i = j := by
  have := pivot_le w
  by_cases a : pivot w ≤ j
  · exact ⟨j-pivot w,by omega,by unfold rank; split <;> omega⟩
  · exact ⟨j+size w-pivot w,by omega,by unfold rank; split <;> omega⟩

theorem base (h : i < size w) : stamp w (rank w i) < w.length :=
  (Retain.spec (rank_lt h)).1

theorem parity (w : Word) (i : ℕ) : forward w i % 2 = stamp w (rank w i) % 2 := by
  have := period_even w
  unfold forward
  split <;> omega

theorem modulus (h : i < size w) : forward w i % period w = stamp w (rank w i) := by
  have b := base h
  have := period_long w
  unfold forward
  split <;> simp [Nat.mod_eq_of_lt (show stamp w (rank w i) < period w by omega)]

theorem hydro (h : i < size w) : w[forward w i % period w]? = some Letter.H := by
  rw [modulus h]
  exact Retain.isH (rank_lt h)

theorem forward_bound (h : i < size w) : forward w i + 2 < 2 * period w := by
  have := base h
  have := period_long w
  unfold forward
  split <;> omega

theorem ordered (a : i < j) (b : j < size w) :
    forward w i < forward w j ∧ forward w j < forward w i + period w := by
  have x := base (a.trans b)
  have y := base b
  have z := period_long w
  have f (l : rank w i < rank w j) := Retain.strict l (rank_lt b)
  have g (l : rank w j < rank w i) := Retain.strict l (rank_lt (a.trans b))
  unfold forward
  split_ifs with h k
  · have := f (by unfold rank; split_ifs; omega)
    omega
  · have := g (by unfold rank; split_ifs; omega)
    omega
  · omega
  · have := f (by unfold rank; split_ifs; omega)
    omega

end Circle
end
end CubicHP.Ratio
