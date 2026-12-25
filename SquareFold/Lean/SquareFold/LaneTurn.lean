module

public import SquareFold.LaneKey

/-! Cyclic comparison and the reserved rank in a least balanced word. -/
@[expose] public section
namespace SquareFold.Lane
open Circle Circle.Orbit

variable {n k x r : ℕ} {c : Fin n → Bool}

theorem key_ext (h : x < 2^n) (e : ∀ i : Fin n, x.testBit i.val = c i) : key c = x := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases t : j < n
  · exact (key_read c ⟨j,t⟩).trans (e _).symm
  have u := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt t)
  rw [key,Nat.testBit_lt_two_pow ((first_bound c n).trans_le u),Nat.testBit_lt_two_pow (h.trans_le u)]

theorem first_one (h : 1 < n) (pos : 0 < (Finset.univ.filter fun i => c i = true).card)
    (can : Least c) : c ⟨0,by omega⟩ = true := by
  by_contra! bad
  let a : Fin n := ⟨1,h⟩
  have eq : key (c ∘ rot a) = key c / 2 := by
    apply key_ext ((Nat.div_le_self _ 2).trans_lt (first_bound c n))
    intro i
    rw [Nat.testBit_div_two]
    by_cases p : i.val+1 < n
    · have z : rot a i = ⟨i.val+1,p⟩ := by
        apply Fin.ext; simp only [rot,a]; split <;> omega
      rw [Function.comp_apply,z]
      exact key_read c ⟨i.val+1,p⟩
    have e : rot a i = ⟨0,by omega⟩ := by
      apply Fin.ext; simp only [rot,a]; split <;> omega
    have u := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt p)
    rw [Function.comp_apply,e,Nat.testBit_lt_two_pow ((first_bound c n).trans_le u)]
    exact (Bool.eq_false_iff.mpr bad).symm
  have le := can.1 a
  rw [eq] at le
  obtain ⟨i,b⟩ := Finset.card_pos.mp pos
  have z := key_read c i
  rw [show key c = 0 by omega,(Finset.mem_filter.mp b).2] at z
  simp at z

def cycle (n h x : ℕ) :=
  let p := x <<< h
  (p ||| (p >>> n)) % 2^n

theorem cycle_bit (h : x < 2^n) (d i : Fin n) :
    (cycle n (n-d.val) x).testBit i.val = x.testBit (rot d i).val := by
  simp only [cycle,Nat.testBit_mod_two_pow,i.isLt,decide_true,Bool.true_and,
    Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,rot]
  split
  · rename_i u
    have a : ¬ i.val ≥ n-d.val := by omega
    rw [show n+i.val-(n-d.val) = d.val+i.val by omega]
    simp [a]; omega
  rename_i u
  have p : i.val ≥ n-d.val := by omega
  have b := Nat.pow_le_pow_right (by decide : 0 < 2) (show n ≤ n+i.val-(n-d.val) by omega)
  rw [Nat.testBit_lt_two_pow (h.trans_le b),show i.val-(n-d.val) = d.val+i.val-n by omega]
  simp [p]

theorem cyc_bound {u : ℕ} (d : Fin n) (h : u < 2^n)
    (p : ∀ i : Fin n, c i = true → u.testBit i.val = true) :
    key (c ∘ rot d) ≤ cycle n (n-d.val) u := by
  have e : key (color n u ∘ rot d) = cycle n (n-d.val) u :=
    key_ext (Nat.mod_lt _ (Nat.two_pow_pos _)) (cycle_bit h d)
  rw [← e]
  exact mono (fun i => p (rot d i))

theorem suffix_bits (a : lower k x ≤ key c) (b : key c < upper k x)
    {i : Fin n} (h : k ≤ i.val) : x.testBit (i.val-k) = c i := by
  conv => lhs; rw [← member a b,Nat.testBit_div_two_pow,Nat.sub_add_cancel h]
  exact key_read c i

theorem high_bits (a : lower k x ≤ key c) (b : key c < upper k x)
    (i : Fin n) (e : c i = true) : (upper k x - 1).testBit i.val = true := by
  have h := Nat.two_pow_pos k
  have q : upper k x - 1 = 2^k*x+(2^k-1) := by
    rw [upper,Nat.shiftLeft_eq,Nat.add_mul,Nat.mul_comm x]
    omega
  rw [q,Nat.testBit_two_pow_mul_add _ (by omega : 2^k-1 < 2^k),Nat.testBit_two_pow_sub_one]
  split
  · exact decide_eq_true ‹_›
  exact (suffix_bits a b (by omega)).trans e

theorem low_bits (a : lower k x ≤ key c) (b : key c < upper k x)
    (i : Fin n) (e : flip c i = true) : (2^n-1-lower k x).testBit i.val = true := by
  have p : lower k x < 2^n := a.trans_lt (first_bound c _)
  rw [show 2^n-1-lower k x = 2^n-(lower k x+1) by omega,
    Nat.testBit_two_pow_sub_succ p,lower,Nat.testBit_shiftLeft]
  by_cases h : k ≤ i.val
  · rw [suffix_bits a b h]
    simpa [i.isLt,h,Circle.flip] using e
  simp [i.isLt,h]

theorem top_bound (a : lower k x ≤ key c) (h : k ≤ n) :
    upper k x ≤ 2^n := by
  have lo := a.trans_lt (first_bound c n)
  rw [lower,Nat.shiftLeft_eq] at lo
  have z : 2^n = 2^(n-k)*2^k := by rw [← pow_add,Nat.sub_add_cancel h]
  rw [z] at lo
  have l := Nat.lt_of_mul_lt_mul_right lo
  rw [upper,Nat.shiftLeft_eq,z]
  exact Nat.mul_le_mul_right _ l

end SquareFold.Lane
