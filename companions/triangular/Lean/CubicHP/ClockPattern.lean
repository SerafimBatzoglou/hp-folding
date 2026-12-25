module

public import CubicHP.Returns

/-! A width-period test. The three zero positions already fix the
    orientation and the packet phase, for every positive bit width. -/
@[expose] public section
namespace CubicHP

def tick (w i : ℕ) : ℕ :=
  if i % K w = 0 ∨ i % K w = 1 ∨ i % K w = 3 then 0 else 2

variable {w i : ℕ}

theorem tick_zero : tick w i = 0 ↔ i % K w = 0 ∨ i % K w = 1 ∨ i % K w = 3 := by
  unfold tick
  split <;> simp_all

theorem tick_start (pos : 0 < w) (a : tick w i = 0) (b : tick w (i+1) = 0) :
    i % K w = 0 := by
  have bound : 10 ≤ K w := by unfold K; omega
  rw [tick_zero] at a b
  rw [← Nat.mod_add_mod,Nat.mod_eq_of_lt (by omega)] at b
  omega

theorem tick_before (pos : 0 < w) (a : tick w i = 0) : (i+2) % K w ≠ 0 := by
  have bound : 10 ≤ K w := by unfold K; omega
  rw [tick_zero] at a
  rw [← Nat.mod_add_mod,Nat.mod_eq_of_lt (by omega)]
  omega

/-- i is the smaller absolute gate index of the candidate data window. -/
def readSlot (w i : ℕ) (rev : Bool) (t : ℕ) :=
  i + if rev then K w-1-t else t

theorem clock_alignment (pos : 0 < w) (i : ℕ) (rev : Bool)
    (match' : ∀ t < K w, tick w (readSlot w i rev t) = tick w t) :
    rev = false ∧ i % K w = 0 := by
  have bound : 10 ≤ K w := by unfold K; omega
  have z (t : ℕ) (h : t = 0 ∨ t = 1 ∨ t = 3) : tick w (readSlot w i rev t) = 0 := by
    rw [match' t (by omega),tick_zero,Nat.mod_eq_of_lt (by omega)]
    exact h
  have a := z 0 (by simp)
  have b := z 1 (by simp)
  have c := z 3 (by simp)
  cases rev with
  | false => exact ⟨rfl,tick_start pos a b⟩
  | true =>
    simp only [readSlot,↓reduceIte] at a b c
    have adj := tick_start pos b (by rwa [show i+(K w-1-1)+1 = i+(K w-1-0) by omega])
    exact (tick_before pos c (by rwa [show i+(K w-1-3)+2 = i+(K w-1-1) by omega])).elim

end CubicHP
