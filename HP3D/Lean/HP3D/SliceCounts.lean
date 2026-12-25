module

public import HP3D.UniformLimit

/-! The signed price counts and the two movable-layer offers on
infixes of a longer, arbitrarily marked word. -/
@[expose] public section
namespace HP3D.Profile
open Lower Finset

def positive : Test := fun a i => decide (Scan.gap a i ≠ 0)
def long : Test := fun a i => decide (2 ≤ Scan.gap a i)
def prev (a : Gaps) : ℕ → Bool
  | 0 => false
  | i+1 => positive a i
def start : Test := fun a i => !prev a i && positive a i
def missed : Test := fun a => Scan.miss a (Scan.left a)

theorem count_cons (f : Test) (a : Gaps) (s n : ℕ) :
    count f a s (n+1) = (if f a s then 1 else 0) + count f a (s+1) n := by
  rw [count,sum_range_succ',add_comm,add_zero,count]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [show s+(i+1) = s+1+i by omega]

variable {s n : ℕ} {a : Gaps}

theorem slice_counts (e : s+n ≤ a.length) :
    count positive a s n = positives (segment a s n) ∧
    count long a s n = longs (segment a s n) ∧
    count start a s n = starts (prev a s) (segment a s n) := by
  induction n generalizing s with
  | zero => simp [count,segment,positives,longs,starts]
  | succ n ih =>
    have lt : s < a.length := by omega
    obtain ⟨h,g,k⟩ := ih (s:=s+1) (by omega)
    have p : segment a s (n+1) = a[s] :: segment a (s+1) n := by
      rw [segment,List.drop_eq_getElem_cons lt,List.take_succ_cons]; rfl
    rw [p,count_cons,count_cons,count_cons,h,g,k,prev]
    by_cases z : a[s] = 0 <;> cases w : prev a s <;>
      simp [positive,long,start,positives,longs,starts,w,Scan.gap,List.getElem?_eq_getElem lt,z]
    all_goals rw [show (a[s] != 0) = true from bne_iff_ne.mpr z]

theorem rows_take (a : Gaps) (m n : ℕ) (h : RowsOK a m) : RowsOK (a.take n) m := by
  intro i k l u
  rw [List.length_take] at l
  rw [List.drop_take,List.take_take,min_eq_left (by omega)]
  exact h i k (by omega) u

theorem shifted {e : Scan.Edges} (h : s+n ≤ a.length) :
    Menu.ones (Scan.word a e >>> s) n = count (fun b => Scan.miss b e) a s n := by
  rw [Scan.ones_card,card_filter,count]
  apply sum_congr rfl
  intro j l
  rw [mem_range] at l
  simp only [Nat.testBit_shiftRight,Scan.word,Scan.bit_eq _ (by omega : s+j < a.length)]

theorem inherited (h : s+n ≤ a.length) :
    35*n + 12*count positive a s n ≤
      12*value 4 (segment a s n) + 9*count missed a s n + 1438 ∧
    149*n + 50*count positive a s n ≤
      50*value 4 (segment a s n) + 60*count missed a s n + 4402 := by
  have u := rows_take _ _ n ((Scan.left_ok a).loans.rows.drop s)
  have e := And.intro (Menu.offer33 _ _ u) (Menu.offer34 _ _ u)
  have v : Menu.ones (Scan.word a (Scan.left a) >>> s) n = count missed a s n := shifted h
  rw [(slice_counts h).1]
  unfold segment at *
  rw [show ((a.drop s).take n).length = n from size h,v] at e
  exact e

end HP3D.Profile
