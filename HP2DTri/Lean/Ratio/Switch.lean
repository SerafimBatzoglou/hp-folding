module
public import Ratio.Compare

/-! A switch mask chooses entire lanes. Its bit pattern is validated
once independently of the scores it is used to route. -/
@[expose] public section
namespace Ratio.Lanes

theorem ones (x i : ℕ) : get x i &&& 1023 = get x i := by
  rw [show (1023 : ℕ) = 2^10 - 1 by rfl,Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt (bound x i)

def solid (n m : ℕ) : Bool :=
  let low := m &&& fill n 511
  Nat.beq (low+low) (m &&& fill n 1022)

theorem solid_bit {n m : ℕ} (h : solid n m) (i : ℕ) (hi : i < n) :
    get m i = 0 ∨ get m i = 1023 := by
  have eq : (m &&& fill n 511) + (m &&& fill n 511) = m &&& fill n 1022 :=
    Nat.beq_eq.mp h
  have p := congrArg (fun a => get a i) eq
  have b (j : ℕ) (hj : j < n) : get (m &&& fill n 511) j ≤ 511 := by
    rw [get_and,get_fill (by decide) _ _ hj]
    exact Nat.and_le_right
  rw [get_add (n := n) (by intro j hj; have := b j hj; omega) _ hi,
    get_and,get_and,get_fill (by decide) _ _ hi,get_fill (by decide) _ _ hi] at p
  have check : ∀ t : Fin 1024, (t.val &&& 511)+(t.val &&& 511) = (t.val &&& 1022) →
      t.val = 0 ∨ t.val = 1023 := by decide +kernel
  exact check ⟨_,bound m i⟩ p

def choose (m x y : ℕ) := x ^^^ ((x ^^^ y) &&& m)
theorem get_choose {n m : ℕ} (h : solid n m) (x y i : ℕ) (hi : i < n) :
    get (choose m x y) i = if get m i = 0 then get x i else get y i := by
  rw [choose,get_xor,get_and]
  rcases solid_bit h i hi with e|e
  · simp [e]
  · rw [e,ones,get_xor]
    simp [← Nat.xor_assoc]

structure Switch where
  dist : ℕ
  up : ℕ
  down : ℕ

namespace Switch
variable (s : Switch)

def test (n : ℕ) :=
  decide (s.dist ≤ n) && solid n s.up && solid n s.down &&
    Nat.beq (s.up &&& (fill n 1023 <<< (10*(n-s.dist)))) 0 &&
    Nat.beq (s.down &&& fill s.dist 1023) 0

def apply (x : ℕ) := choose s.down
  (choose s.up x (x >>> (10*s.dist))) (x <<< (10*s.dist))

def source (i : ℕ) :=
  if get s.down i = 0 then if get s.up i = 0 then i else s.dist+i
  else i-s.dist

theorem valid {n : ℕ} (a : s.test n) (x i : ℕ) (hi : i < n) :
    s.source i < n ∧ get (s.apply x) i = get x (s.source i) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,Nat.beq_eq] at a
  obtain ⟨⟨⟨⟨hd,u⟩,d⟩,top⟩,bot⟩ := a
  have z : get 0 i = 0 := by simp [get]
  rw [apply,get_choose d _ _ _ hi,get_choose u _ _ _ hi,get_left,get_right,source]
  split
  · split
    · exact ⟨hi,rfl⟩
    · next h =>
      refine ⟨?_,rfl⟩
      by_contra! b
      apply h
      have e := congrArg (fun v => get v i) top
      rw [get_and,get_left,ite_eq_left (by omega),get_fill (by decide) _ _ (by omega),
        ones,z] at e
      exact e
  · next h =>
    have le : s.dist ≤ i := by
      by_contra! b
      apply h
      have e := congrArg (fun v => get v i) bot
      rw [get_and,get_fill (by decide) _ _ b,ones,z] at e
      exact e
    exact ⟨by omega,ite_eq_left le⟩

end Switch
end Ratio.Lanes
