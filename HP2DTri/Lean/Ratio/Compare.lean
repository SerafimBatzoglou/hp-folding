module
public import Ratio.Lanes

/-! Simultaneous score comparisons. The top bit of each ten-bit lane is
reserved for the comparison result. Addition never overflows the lane. -/
@[expose] public section
namespace Ratio.Lanes

def Bounded (n x c : ℕ) := ∀ i < n, get x i ≤ c

def bit (z i : ℕ) := (get z i).testBit 9
def every (n z : ℕ) := Nat.beq (z &&& fill n 512) (fill n 512)

theorem all_bits {n z : ℕ} (e : every n z) (i : ℕ) (hi : i < n) : bit z i := by
  have h := congrArg (fun a => bit a i) (Nat.beq_eq.mp e)
  simp only [bit,get_and,get_fill (by decide : 512 < 1024) n i hi,Nat.testBit_and] at h
  exact (Bool.and_eq_true_iff.mp (show _ = true from h)).1

theorem bit_or (x y i : ℕ) : bit (x ||| y) i = (bit x i || bit y i) := by
  rw [bit,get_or,Nat.testBit_or]; rfl

theorem complement {x : ℕ} (h : x ≤ 511) : 511 ^^^ x = 511 - x := by
  have ok : ∀ i : Fin 512, 511 ^^^ i.val = 511 - i.val := by decide +kernel
  exact ok ⟨x,by omega⟩

def meets (n x y : ℕ) := (x + fill n 1) + (fill n 511 ^^^ y)

theorem bit_meets {n x y : ℕ} (a : Bounded n x 511) (b : Bounded n y 511)
    {i : ℕ} (hi : i < n) : bit (meets n x y) i = true ↔ get y i ≤ get x i := by
  have plus (j : ℕ) (hj : j < n) : get (x + fill n 1) j = get x j + 1 := by
    rw [get_add (n := n) _ j hj,get_fill (by decide) _ _ hj]
    intro k hk
    rw [get_fill (by decide) _ _ hk]
    have := a _ hk
    omega
  have comp (j : ℕ) (hj : j < n) : get (fill n 511 ^^^ y) j = 511 - get y j := by
    rw [get_xor,get_fill (by decide) _ _ hj,complement (b _ hj)]
  unfold bit meets
  rw [get_add (n := n) _ i hi,plus i hi,comp i hi,Nat.testBit_eq_decide_div_mod_eq,
    decide_eq_true_eq]
  · have := a i hi
    have := b i hi
    omega
  · intro j hj
    rw [plus j hj,comp j hj]
    have := a j hj
    omega

theorem fill_bound {c b : ℕ} (h : c < 1024) (e : c ≤ b) (n : ℕ) :
    Bounded n (fill n c) b := fun i hi => (get_fill h _ i hi).le.trans e

def proper (n x : ℕ) : Bool :=
  Nat.beq (x &&& fill n 255) x &&
    every n (meets n x (fill n 98) ||| meets n 0 x)

theorem zero_bound (n c : ℕ) : Bounded n 0 c := fun i _ => by simp [get]

theorem proper_bound {n x : ℕ} (ok : proper n x) : Bounded n x 255 := by
  have h := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp ok).1
  intro i hi
  have e := congrArg (fun a => get a i) h
  simp only [get_and,get_fill (by decide : 255 < 1024) n i hi] at e
  exact e ▸ Nat.and_le_right

theorem proper_gap {n x : ℕ} (ok : proper n x) {i : ℕ} (hi : i < n) :
    get x i = 0 ∨ 98 ≤ get x i := by
  have b : Bounded n x 511 := fun j hj => (proper_bound ok j hj).trans (by decide)
  have h := all_bits (Bool.and_eq_true_iff.mp ok).2 i hi
  rw [bit_or,Bool.or_eq_true,bit_meets b (fill_bound (by decide) (by decide) _) hi,
    bit_meets (zero_bound _ _) b hi,get_fill (by decide) _ _ hi] at h
  have e : get 0 i = 0 := by simp [get]
  omega

end Ratio.Lanes
