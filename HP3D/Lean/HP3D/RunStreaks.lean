module

public import HP3D.RunSizes

/-! Recover the bit of streak memory from the actual completed runs. A cut may affect two requests and the final sentinel. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical
noncomputable section

open History

def ask (b : Bool) (m : ℕ) := b && decide (m = 2)
def nextBit (b : Bool) (m : ℕ) := if nonsingle m then active m else b

def requests : Bool → List ℕ → ℕ
  | _, [] => 0
  | b, m::l => (if ask b m then 1 else 0) + requests (nextBit b m) l

def firstTwo : Test := fun a i => positive a i && ask (memory a i) (age a i)

theorem prev_iff (a : Gaps) (i : ℕ) :
    nonsingle (age a i) = !prev a i := by
  cases i with
  | zero => rfl
  | succ i => cases i with
    | zero => cases h : positive a 0 <;> simp [nonsingle,prev,age,h]
    | succ i =>
      rw [age,age,prev]
      cases positive a i <;> cases positive a (i+1) <;> simp [nonsingle]

theorem two_back (a : Gaps) (i : ℕ) :
    active (age a i) = (!prev a i && !prev a (i-1)) := by
  cases i with
  | zero => rfl
  | succ i =>
    rw [age,prev,Nat.add_sub_cancel,← prev_iff]
    cases positive a i <;> simp [active,nonsingle]

theorem remembers (a : Gaps) (i : ℕ) :
    memory a (i+1) = if positive a i then nextBit (memory a i) (age a i) else memory a i := by
  rw [memory,nextBit,prev_iff,two_back,start]
  cases positive a i <;> cases prev a i <;> simp

theorem actual (a : Gaps) (s n : ℕ) (e : s+n ≤ a.length) :
    requests (memory a s) (sizes (age a s) (segment a s n)) =
      count firstTwo a s n + if ask (memory a (s+n)) (age a (s+n)) then 1 else 0 := by
  induction n generalizing s with
  | zero => simp [segment,sizes,count,requests]
  | succ n ih =>
    have l : s < a.length := by omega
    have p : segment a s (n+1) = a[s] :: segment a (s+1) n := by
      rw [segment,List.drop_eq_getElem_cons l,List.take_succ_cons]; rfl
    have h := ih (s+1) (by omega)
    rw [count_cons,p,sizes,show s+(n+1)=s+1+n by omega]
    rw [age,remembers] at h
    by_cases z : a[s] = 0 <;>
      simp only [firstTwo,positive,Scan.gap,List.getElem?_eq_getElem l,Option.getD_some,
        ne_eq,z,not_true_eq_false,not_false_eq_true,decide_false,decide_true,Bool.false_and,
        Bool.true_and,Bool.false_eq_true,ite_false,ite_true,requests] at h ⊢ <;> omega

theorem incoming (l : List ℕ) (b c : Bool) :
    requests b l ≤ requests c l + 1 := by
  induction l with
  | nil => simp [requests]
  | cons m l ih =>
    rw [requests,requests,nextBit,nextBit]
    by_cases p : 2 ≤ m
    · simp only [nonsingle,p,decide_true,ite_true]
      split_ifs <;> omega
    simpa [nonsingle,p,ask,show m ≠ 2 by omega] using ih

theorem change_start (a : Gaps) (m r : ℕ) (b c : Bool) :
    requests b (sizes m a) ≤ requests c (sizes r a) + 2 := by
  induction a generalizing m r with
  | nil => simp only [sizes,requests]; split_ifs <;> omega
  | cons k a ih =>
    rw [sizes,sizes]
    split
    · exact ih _ _
    have := incoming (sizes 1 a) (nextBit b m) (nextBit c r)
    rw [requests,requests]
    split_ifs <;> omega

theorem approx_requests (a : Gaps) (s n : ℕ) (e : s+n ≤ a.length) :
    requests true (sizes 1 (segment a s n)) ≤ count firstTwo a s n + 3 ∧
    count firstTwo a s n ≤ requests true (sizes 1 (segment a s n)) + 2 := by
  have := actual a s n e
  have := change_start (segment a s n) 1 (age a s) true (memory a s)
  have := change_start (segment a s n) (age a s) 1 (memory a s) true
  split_ifs at * <;> omega

end
end HP3D.Profile.Runs
