module

public import CubicHP.ClimbRun

/-! Pair the arms at an odd gap. Equal extensions give the short tip.
One additional level of the outgoing arm gives the three-step tip. -/
@[expose] public section
namespace CubicHP.Ratio.Single
open Weave

def extend (a : ℕ → ℕ) (n k : ℕ) :=
  if k ≤ n then a k else a n + 2*(k-n)

variable {n m i j k : ℕ} {a u v : ℕ → ℕ} {b : Bool}

theorem Rhythm.extend (r : Rhythm b a n) (_l : n ≤ m) : Rhythm b (Single.extend a n) m := by
  refine ⟨by simpa [Single.extend] using r.start,?_,?_⟩
  · intro i _
    rw [Single.extend]
    split
    · exact r.even _ (by assumption)
    have := r.even _ le_rfl
    omega
  intro i j h _
  rw [Single.extend,Single.extend]
  split_ifs
  · exact r.strict _ _ h (by omega)
  · have := r.mono (i := i) (by omega) (le_refl n)
    omega
  all_goals omega

theorem extend_add (a : ℕ → ℕ) (n k : ℕ) : extend a n (n+k) = a n + 2*k := by
  by_cases h : k = 0
  · simp [h,extend]
  rw [extend,ite_eq_right (by omega),Nat.add_sub_cancel_left]

/-- Both u and v are indexed from the center towards the tip.
Their real levels are 0 through n, inclusive. -/
structure Ordered (n : ℕ) (u v : ℕ → ℕ) : Prop where
  out : Rhythm false u n
  odd : ∀ i ≤ n, v i % 2 = 1
  decreasing : ∀ i j, i < j → j ≤ n → v j < v i
  tip : u n < v n

def rear (v : ℕ → ℕ) (k : ℕ) := v 0 - v k

def far (n : ℕ) (u v : ℕ → ℕ) := n + (v n-u n+1)/4
def near (n : ℕ) (u v : ℕ → ℕ) := n + (v n-u n)/4

def outward (n : ℕ) (u v : ℕ → ℕ) := climb false (extend u n) (far n u v)
def inward (n : ℕ) (u v : ℕ → ℕ) := climb true (extend (rear v) n) (near n u v)
def apex (n : ℕ) (u v : ℕ → ℕ) := extend u n (far n u v)
def remnant (n : ℕ) (u v : ℕ → ℕ) := extend (rear v) n (near n u v)

def pair (n : ℕ) (u v : ℕ → ℕ) : Line := fun j =>
  if j ≤ apex n u v then outward n u v j else inward n u v (v 0-j)

namespace Ordered
variable (q : Ordered n u v)
include q

theorem reverse (h : i ≤ j) (l : j ≤ n) : v j ≤ v i := by
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  exact (q.decreasing _ _ h l).le

theorem backward : Rhythm true (rear v) n := by
  refine ⟨by simp [rear],?_,?_⟩
  · intro i l
    have := q.odd i l
    have := q.odd 0 (by omega)
    unfold rear
    omega
  intro i j e l
  have := q.decreasing i j e l
  have := q.reverse (Nat.zero_le _) (e.le.trans l)
  unfold rear
  omega

theorem left : Rhythm false (extend u n) (far n u v) :=
  q.out.extend (Nat.le_add_right _ _)

theorem right : Rhythm true (extend (rear v) n) (near n u v) :=
  q.backward.extend (Nat.le_add_right _ _)

theorem reach : far n u v = near n u v ∨ far n u v = near n u v+1 := by
  have := q.tip
  unfold far near
  omega

theorem length : apex n u v + 1 + remnant n u v = v 0 := by
  have := q.reverse (Nat.zero_le _) le_rfl
  have := q.tip
  have := q.out.even n le_rfl
  have := q.odd n le_rfl
  rw [apex,remnant,far,near,extend_add,extend_add,rear]
  omega

theorem before (l : i ≤ n) : u i ≤ apex n u v := by
  have h := q.left.mono (i := i) (l.trans (Nat.le_add_right _ _)) le_rfl
  rwa [extend,ite_eq_left l] at h

theorem after (l : i ≤ n) : apex n u v < v i := by
  have h := q.right.mono (i := i) (l.trans (Nat.le_add_right _ _)) le_rfl
  rw [extend,ite_eq_left l] at h
  change v 0-v i ≤ remnant n u v at h
  have := q.length
  omega

theorem first : pair n u v 0 = (0,0,0) := by
  rw [pair,ite_eq_left (Nat.zero_le _)]
  exact q.left.start_out

theorem exit : pair n u v (v 0) = (0,2,-1) := by
  rw [pair,ite_eq_right (q.after (Nat.zero_le _)).not_ge,Nat.sub_self]
  exact q.right.start_in

theorem early (l : i ≤ n) : pair n u v (u i) = anchor false i := by
  rw [pair,ite_eq_left (q.before l)]
  have h := q.left.at_anchor (l.trans (Nat.le_add_right _ _))
  rwa [extend,ite_eq_left l] at h

theorem late (l : i ≤ n) : pair n u v (v i) = anchor true i := by
  rw [pair,ite_eq_right (q.after l).not_ge]
  have h := q.right.at_anchor (l.trans (Nat.le_add_right _ _))
  rwa [extend,ite_eq_left l] at h

theorem elbow (l : i < n) : pair n u v (u i+1) = ray false true (i+1) 1 := by
  have := q.out.strict _ _ l le_rfl
  have := q.before (le_refl n)
  rw [pair,ite_eq_left (by omega)]
  have h := q.left.after_anchor (l.trans_le (Nat.le_add_right _ _))
  rwa [extend,ite_eq_left l.le] at h

theorem joins : Adj (outward n u v (apex n u v)) (inward n u v (remnant n u v)) := by
  unfold outward inward apex remnant
  rw [q.left.at_anchor le_rfl,q.right.at_anchor le_rfl]
  exact across q.reach

end Ordered
end CubicHP.Ratio.Single
