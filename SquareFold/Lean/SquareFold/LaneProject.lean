module

public import SquareFold.LaneBlock

/-! Encode the one or two guaranteed suborders of a key interval.
The fixed bit at rank zero belongs to both suborders. -/
@[expose] public section
namespace SquareFold.Lane
open Circle Circle.Orbit

variable {m t k i j x a b p q z : ℕ}

theorem word_cat (h : z < 2^p) (q x : ℕ) :
    word (p+q) (z ||| (x <<< p)) = word p z ++ word q x := by
  apply List.ext_getElem (by simp [word])
  intro l u v
  by_cases e : l < p
  · rw [List.getElem_append_left (by simpa [word])]
    simp [word,color,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.not_le.mpr e]
  have w : p ≤ l := by omega
  rw [List.getElem_append_right (by simpa [word])]
  have r := Nat.pow_le_pow_right (by decide : 0 < 2) w
  simp [word,color,Nat.testBit_or,Nat.testBit_shiftLeft,w,Nat.testBit_lt_two_pow (h.trans_le r)]

theorem word_ones (p : ℕ) : word p (2^p-1) = Projection.ones p := by
  apply List.ext_getElem (by simp [word,Projection.ones])
  intro l u v
  have h : l < p := by simpa [word] using u
  simp [word,color,Nat.testBit_two_pow_sub_one,h,Projection.ones]

theorem word_zeros (p : ℕ) : word p 0 = Projection.zeros p := by
  apply List.ext_getElem (by simp [word,Projection.zeros])
  intro l u v
  simp [word,color,Projection.zeros]

theorem word_run (p q : ℕ) : word (p+q) (2^p-1) = Projection.ones p ++ Projection.zeros q := by
  have h := Nat.two_pow_pos p
  simpa [word_ones,word_zeros] using word_cat (by omega : 2^p-1 < 2^p) q 0

def leftHead (i j : ℕ) := 1 ||| ((2^j-1) <<< (i+1))
def leftKey (i j x : ℕ) := leftHead i j ||| (x <<< (i+j+1))
def rightKey (p q x : ℕ) := (2^p-1) ||| (x <<< (p+q))

theorem left_word (i j q x : ℕ) :
    word (i+j+1+q) (leftKey i j x) =
      true :: ((Projection.zeros i ++ Projection.ones j) ++ word q x) := by
  have h := Nat.two_pow_pos j
  have le : 1 < 2^(i+1) := by have := Nat.two_pow_pos i; rw [pow_succ]; omega
  have w : leftHead i j < 2^(i+j+1) := by
    rw [show i+j+1 = j+(i+1) by omega]
    apply Nat.or_lt_two_pow
    · exact le.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.shiftLeft_eq,pow_add 2 j]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
  rw [leftKey,word_cat w,leftHead,show i+j+1 = i+1+j by omega,word_cat le,word_ones]
  have e : word (i+1) 1 = true :: Projection.zeros i := by
    simpa [Nat.add_comm,Projection.ones] using word_run 1 i
  rw [e]; rfl

theorem right_word (p a q x : ℕ) :
    word (p+1+a+q) (rightKey (p+1) a x) =
      true :: ((Projection.ones p ++ Projection.zeros a) ++ word q x) := by
  have h := Nat.two_pow_pos (p+1)
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : p+1 ≤ p+1+a)
  rw [rightKey,word_cat (by omega : 2^(p+1)-1 < 2^(p+1+a)),word_run]
  simp [Projection.ones,List.replicate_succ]

theorem Range.project (hm : 0 < m) (hk : 1 ≤ k) (u : k ≤ 2*m)
    (ab : a+b+1 = k) (bw : b+1+weight (2*m-k) x = m) (ai : i ≤ a) (bj : j ≤ b)
    (sz : 2 ≤ i+j+1+(2*m-k))
    (left : Covered t (i+j+1+(2*m-k)) (leftKey i j x))
    (right : 0 < i → 0 < j →
      Covered t (b-j+1+1+(a-i+1)+(2*m-k)) (rightKey (b-j+1+1) (a-i+1) x)) :
    Range m t (lower k x) (upper k x) := by
  intro col gap v can lo hi
  obtain ⟨s,eq,cc,dd⟩ := reserved hm hk u v can lo hi
  have ca : a = s.count false := by omega
  have cb : b = s.count true := by omega
  have one : (Projection.zeros i ++ Projection.ones j).Sublist s → HitTarget t gap := by
    intro sub
    apply left.sublist v sz
    change (word _ _).Sublist _
    rw [left_word,eq]
    exact (sub.append_right _).cons_cons true
  by_cases h : 0 < i
  · by_cases l : 0 < j
    · rcases blocks s a b i j ca cb h ai l bj with r | r
      · exact one r
      apply (right h l).sublist v (by omega)
      change (word _ _).Sublist _
      rw [right_word,eq]
      exact (r.append_right _).cons_cons true
    apply one
    simpa [Projection.zeros,Projection.ones,show j=0 by omega,List.replicate_sublist_iff] using
      (ai.trans_eq ca)
  apply one
  simpa [Projection.zeros,Projection.ones,show i=0 by omega,List.replicate_sublist_iff] using
    (bj.trans_eq cb)

end SquareFold.Lane
