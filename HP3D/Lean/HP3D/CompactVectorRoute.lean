module

public import HP3D.CompactPairedLower

/-! Reuse a column sum whenever the selected features agree. Each leaf checks its own entire subset of the quotient. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Vector
open HP3D.Wide

open Local.Batch.Quotient

inductive Route where
  | done
  | branch (l : ℕ) (left right : Route)

def region (m l : ℕ) := m &&& field l
def outside (m l : ℕ) := m ^^^ region m l
def full := 2^width-1

def steady (m : ℕ) (ls : List ℕ) := ls.all fun l =>
  decide (l ≠ 8) && (decide (region m l = 0) || decide (region m l = m))

def covers (ls : List ℕ) (m : ℕ) : Route → Bool
  | .done => steady m ls
  | .branch l a b => decide (l ≠ 8) && covers ls (region m l) a && covers ls (outside m l) b

def subtotal (k n m : ℕ) : Matrix → Block
  | [] => ⟨0,0⟩
  | (l,f)::xs =>
    if region m l = 0 then subtotal k n m xs
    else (Tensor.stack k 1 f n).plus (subtotal k n m xs)

def route (k n : ℕ) (d : Matrix) (j : ArcId) (m : ℕ) : Route → Block
  | .done => subtotal k n m d
  | .branch l a b =>
    if bit l j then route k n d j (region m l) a else route k n d j (outside m l) b

def index (j : ArcId) := (Trim.restore j).1.val

theorem region_bit {m l : ℕ} {j : ArcId} (h : m.testBit (index j)) (u : l ≠ 8) :
    (region m l).testBit (index j) = bit l j := by
  simp only [region,Nat.testBit_and,h,Bool.true_and,bit,charge,ite_eq_right u]
  rfl

theorem subtotal_eq {m : ℕ} {j : ArcId} {d : Matrix} (k n : ℕ)
    (h : m.testBit (index j)) (s : steady m (labels d)) :
    subtotal k n m d = code k n j d := by
  induction d with
  | nil => rfl
  | cons e d ih =>
    obtain ⟨l,f⟩ := e
    simp only [steady,labels,List.map_cons,List.all_cons,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq] at s
    have a := region_bit h s.1.1
    rw [subtotal,code,ih s.2,← a]
    rcases s.1.2 with u|u
    · simp [u]
    have v : m ≠ 0 := by intro r; simp [r] at h
    simp [u,h,v]

theorem route_eq {k n m : ℕ} {j : ArcId} {d : Matrix} {t : Route}
    (h : m.testBit (index j)) (s : covers (labels d) m t) :
    route k n d j m t = code k n j d := by
  induction t generalizing m with
  | done => exact subtotal_eq k n h s
  | branch l a b ia ib =>
    simp only [covers,Bool.and_eq_true,decide_eq_true_eq] at s
    have e := region_bit h s.1.1
    rw [route]
    split
    · exact ia (e.trans ‹_›) s.1.2
    · apply ib _ s.2
      simp_all only [outside,Nat.testBit_xor]
      rfl

theorem routed {k n : ℕ} {d : Matrix} {t : Route} (j : ArcId)
    (s : covers (labels d) full t) :
    Represents k n (route k n d j full t) (fun i => cost j i d) := by
  have b : index j < width := (Trim.restore j).1.isLt
  have h : full.testBit (index j) := by simp [full,Nat.testBit_two_pow_sub_one,b]
  rw [route_eq h s]
  exact represents ..
end Vector

end
end HP3D.Profile.Compact
