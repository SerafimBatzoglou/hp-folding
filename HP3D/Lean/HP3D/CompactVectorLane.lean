module

public import HP3D.CompactVectorFast

/-! Read an entire bounded integer column by masking and subtracting its bias. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace Vector
open HP3D.Wide

namespace Lane

/-- Leave room for several hundred active signed features in each lane. -/
def half (k : ℕ) := 2^(k-11)
def cap (k : ℕ) := 2*half k-1

def strip (k n x : ℕ) := x &&& pack k (fun _ => cap k) n
def read (k n x i : ℕ) : ℤ := (digit k (strip k n x) i:ℤ) - half k
def block (k n x : ℕ) : Block :=
  ⟨(strip k n x:ℤ) - pack k (fun _ => half k) n, cap k + half k⟩

theorem certified (k n x : ℕ) : Represents k n (block k n x) (read k n x) := by
  have lt : cap k < base k := by
    have h := Nat.pow_le_pow_right (show 0 < 2 by decide) (show k-11+1 ≤ k+1 by omega)
    rw [pow_succ,mul_comm] at h
    have j := pos k
    unfold cap half base at *
    omega
  obtain ⟨h,d⟩ := fits (k:=k) (n:=n) (f:=fun _ => cap k) (fun _ _ => lt)
  have a : Represents k n ⟨strip k n x,cap k⟩ (fun i => digit k (strip k n x) i) := by
    have b : strip k n x < base k ^ n := lt_of_le_of_lt Nat.and_le_right h
    constructor
    · rw [← pack_eq,unpack,Nat.mod_eq_of_lt b]
    intro i hi
    rw [abs_of_nonneg (Int.natCast_nonneg _),Int.ofNat_le]
    rw [strip,digit,Nat.shiftRight_and_distrib,base,Nat.and_mod_two_pow]
    exact Nat.and_le_right.trans (d i hi).le
  exact a.minus (Represents.column (u:=fun _ => half k) (fun _ _ => le_rfl) k)

abbrev Raw := List (ℕ × ℕ)
def matrix (k n : ℕ) (d : Raw) : Matrix := d.map fun e => (e.1,read k n e.2)
def ids (d : Raw) := d.map Prod.fst

def subtotal (k n m : ℕ) : Raw → Block
  | [] => ⟨0,0⟩
  | (l,x)::xs =>
    if region m l = 0 then subtotal k n m xs
    else (block k n x).plus (subtotal k n m xs)

def route (k n : ℕ) (d : Raw) (j : ArcId) (m : ℕ) : Route → Block
  | .done => subtotal k n m d
  | .branch l a b =>
    if bit l j then route k n d j (region m l) a else route k n d j (outside m l) b

theorem steady_cost {m : ℕ} {j : ArcId} {d : Raw} (k n : ℕ)
    (h : m.testBit (index j)) (s : steady m (ids d)) :
    Represents k n (subtotal k n m d) (fun i => cost j i (matrix k n d)) := by
  induction d with
  | nil => exact Represents.zero k n
  | cons e d ih =>
    obtain ⟨l,x⟩ := e
    simp only [steady,ids,List.map_cons,List.all_cons,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq] at s
    have a := region_bit h s.1.1
    have b := ih s.2
    have c := (certified k n x).plus b
    rw [subtotal]
    simp only [matrix,List.map_cons,cost,← a]
    rcases s.1.2 with u|u
    · simp only [u,ite_true,Nat.zero_testBit,Bool.false_eq_true,ite_false,zero_add]
      exact b
    have v : m ≠ 0 := by intro r; simp [r] at h
    simp only [u,ite_eq_right v,h,ite_true]
    exact c

theorem follows (k n : ℕ) {m : ℕ} {j : ArcId} {d : Raw} {t : Route}
    (h : m.testBit (index j)) (s : covers (ids d) m t) :
    Represents k n (route k n d j m t) (fun i => cost j i (matrix k n d)) := by
  induction t generalizing m with
  | done => exact steady_cost k n h s
  | branch l a b ia ib =>
    simp only [covers,Bool.and_eq_true,decide_eq_true_eq] at s
    have e := region_bit h s.1.1
    rw [route]
    split
    · exact ia (e.trans ‹_›) s.1.2
    · apply ib _ s.2
      simp_all only [outside,Nat.testBit_xor]
      rfl

theorem routed {k n : ℕ} {d : Raw} {t : Route} (j : ArcId)
    (s : covers (ids d) full t) :
    Represents k n (route k n d j full t) (fun i => cost j i (matrix k n d)) := by
  have b : index j < Local.Batch.Quotient.width := (Local.Batch.Quotient.Trim.restore j).1.isLt
  have h : full.testBit (index j) := by simp [full,Nat.testBit_two_pow_sub_one,b]
  exact follows _ _ h s

def priced (k n : ℕ) (d : Raw) (t : Route) (v : ℕ) (j : ArcId) :=
  let y := route k n d j full t
  if bit 8 j then (block k n v).plus y else y

def trial (k n : ℕ) (d : Raw) (t : Route) (v : ℕ) (w : Witness) (j : ArcId) :=
  let a := potential k n (w (src j).val)
  let b := potential k n (w (dst j).val)
  (((priced k n d t v j).plus a).minus b).check k n

def fast (k n : ℕ) (d : Raw) (t : Route) (v : ℕ) (w : Witness) :=
  (List.range 2621).all fun i => if h : i < 2621 then trial k n d t v w ⟨i,h⟩ else false

theorem fast_sound {k n : ℕ} {d : Raw} {t : Route} {v : ℕ} {w : Witness}
    (s : covers (ids d) full t) (a : fast k n d t v w)
    {p : ArcId → ℝ} (h : Flow p) {i : ℕ} (hi : i < n) :
    0 ≤ amount (col p) i (matrix k n ((8,v)::d)) := by
  rw [mean,← h.balance (fun u => (entry k n (w u.val) i:ℝ))]
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (h.nonneg j)
  have u : trial k n d t v w j := by
    obtain ⟨l,b⟩ := j
    have q := List.all_eq_true.mp a l (List.mem_range.mpr b)
    rw [dite_eq_left b] at q
    exact q
  have eq : Represents k n (priced k n d t v j) (fun i => cost j i (matrix k n ((8,v)::d))) := by
    simp only [priced,matrix,List.map_cons,cost]
    split
    · exact (certified k n v).plus (routed j s)
    simpa only [zero_add,matrix] using (routed (k:=k) (n:=n) j s)
  have b := ((eq.plus (valid k n (w (src j).val))).minus
    (valid k n (w (dst j).val))).result u i hi
  have c : entry k n (w (dst j).val) i - entry k n (w (src j).val) i ≤ cost j i (matrix k n ((8,v)::d)) :=
    by linarith only [b]
  exact_mod_cast c

end Lane
end Vector

end
end HP3D.Profile.Compact
