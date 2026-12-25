module

public import SquareFold.LaneRoute
public import SquareFold.ShortRegion

/-! Read two copies of the circle from the same three masks. A rank of the
second copy denotes the same H site as in the first. -/
@[expose] public section
namespace SquareFold.Lane.Single
open Circle Circle.Partial

variable {n r t c s l x : ℕ} {a i j : Fin n} {col : Fin n → Bool} {p : Info n}

def One (x : ℕ) := ∃ r : ℕ, x = 2^r

def index (a i : Fin n) := a.val + turn a i
def code (a i : Fin n) := 2^(index a i)
def cap (a : Fin n) := 2^(a.val+n)

theorem ordered : code a i < code a j ↔ turn a i < turn a j := by
  simp only [code,index,Nat.pow_lt_pow_iff_right (by decide : 1 < 2),Nat.add_lt_add_iff_left]

theorem begin_code (a : Fin n) : code a a = 2^a.val := by
  simp [code,index,turn]

theorem before (a i : Fin n) : code a i < cap a := by
  unfold code index cap
  rw [Nat.pow_lt_pow_iff_right (by decide : 1 < 2)]
  unfold turn
  split <;> omega

theorem of_code (e : One x) (lo : code a a ≤ x) (hi : x < cap a) :
    ∃ i : Fin n, x = code a i := by
  obtain ⟨r,rfl⟩ := e
  rw [begin_code,Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at lo
  rw [cap,Nat.pow_lt_pow_iff_right (by decide : 1 < 2)] at hi
  let j : Fin n := ⟨r-a.val,by omega⟩
  refine ⟨rot a j,?_⟩
  rw [code,index,turn_rot]
  exact congrArg (fun k : ℕ => 2^k) (show r = a.val+j.val by dsimp [j]; omega)

def At (i : Fin n) (r : ℕ) := r = i.val ∨ r = i.val+n

theorem located (a i : Fin n) : At i (index a i) := by
  unfold At index turn
  split <;> omega

theorem consecutive (hi : At i r) (hj : At j t) (lo : r < t) (up : t < r+n) :
    next i = j ↔ t = r+1 := by
  rw [Fin.ext_iff,next]
  unfold At at *
  simp only
  split <;> omega

structure Masks (col : Fin n → Bool) (p : Info n) (c s l : ℕ) : Prop where
  color : ∀ i r, At i r → hits c (2^r) = col i
  unit : ∀ i r, At i r → hits s (2^r) = decide (i ∈ p.unit)
  long : ∀ i r, At i r → hits l (2^r) = decide (i ∈ p.long)

theorem bit_mask (c r : ℕ) : c &&& 2^r = if c.testBit r then 2^r else 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and,Nat.testBit_two_pow]
  cases e : c.testBit r
  · by_cases h : r = j
    · subst j; simp [e]
    simp [h]
  by_cases h : r = j
  · subst j; simp [e]
  simp [h]

theorem bit_hit (c r : ℕ) : hits c (2^r) = c.testBit r := by
  rw [hits,bit_mask]
  cases e : c.testBit r <;> simp

theorem near_hit (s r t : ℕ) :
    near s (2^r) (2^t) = (decide (t = r+1) && hits s (2^r)) := by
  change hits ((s &&& 2^r) * 2) (2^t) = _
  rw [bit_hit,bit_hit,bit_mask s r]
  cases e : s.testBit r
  · simp
  simp [← pow_succ,eq_comm,Nat.testBit_two_pow]

namespace Masks
variable (v : Masks col p c s l)
include v

theorem label (a i : Fin n) : hits c (code a i) = col i :=
  v.color _ _ (located a i)

theorem far_at (hi : At i r) (hj : At j t) (lo : r < t) (up : t < r+n) :
    far l (2^r) (2^t) = p.far i j := by
  rw [far,← pow_succ,v.long _ _ hi,Info.far]
  simp only [Nat.pow_lt_pow_iff_right (by decide : 1 < 2),ne_eq,
    consecutive hi hj lo up,show r+1 < t ↔ ¬t = r+1 by omega]
  apply Bool.eq_iff_iff.mpr
  simp

theorem near_at (hi : At i r) (hj : At j t) (lo : r < t) (up : t < r+n) :
    near s (2^r) (2^t) = p.near i j := by
  rw [near_hit,v.unit _ _ hi,Info.near]
  simp only [consecutive hi hj lo up]
  apply Bool.eq_iff_iff.mpr
  simp

theorem far_code (h : turn a i < turn a j) :
    far l (code a i) (code a j) = p.far i j := by
  apply v.far_at (located a i) (located a j)
  · unfold index; omega
  unfold index turn
  split_ifs <;> omega

theorem near_code (h : turn a i < turn a j) :
    near s (code a i) (code a j) = p.near i j := by
  apply v.near_at (located a i) (located a j)
  · unfold index; omega
  unfold index turn
  split_ifs <;> omega

theorem outside (h : code a a < code a i) :
    far l (code a i) (cap a) = p.far i a := by
  apply v.far_at (located a i) (Or.inr rfl)
  · unfold index turn; split <;> omega
  rw [ordered] at h
  unfold index; omega

end Masks
end SquareFold.Lane.Single
