module

public import SquareFold.LaneProject

/-! A single integer equality matches the upper endpoints of a batch
to the next lower endpoints, including its two exterior boundaries. -/
@[expose] public section
namespace SquareFold.Lane

variable {m t n i x y a b : ℕ} {f g : ℕ → ℕ}

theorem head_digit (h : a < B) : read (B*y+a) 0 = a := by
  rw [read,pow_zero,Nat.div_one,Nat.mul_add_mod,Nat.mod_eq_of_lt h]

theorem next_digit (h : a < B) : read (B*y+a) (i+1) = read y i := by
  rw [read,pow_succ',← Nat.div_div_eq_div_mul,Nat.mul_add_div base_pos,
    Nat.div_eq_of_lt h,Nat.add_zero]
  rfl

theorem before_digit (h : i < n) : read (B^n*b+x) i = read x i := by
  have eq : n = i+(n-(i+1)+1) := by omega
  conv => lhs; rw [read,eq,pow_add,pow_succ',Nat.mul_assoc,Nat.mul_add_div (rad_pos _),
    Nat.mul_assoc,Nat.mul_add_mod]
  rfl

theorem last_digit (p : View n x f) (h : b < B) : read (B^n*b+x) n = b := by
  have z : x/B^n%B = 0 := by change read x n = 0; simp [p n]
  rw [read,Nat.mul_add_div (rad_pos _),Nat.add_mod,z,Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt h]

def chain (n x y a b : ℕ) :=
  decide (a < B ∧ b < B ∧ B*y+a = B^n*b+x)

theorem Range.chain_ok (p : View n x f) (q : View n y g) (c : chain n x y a b)
    (rows : ∀ i, i < n → Range m t (f i) (g i)) : Range m t a b := by
  obtain ⟨ha,hb,eq⟩ := of_decide_eq_true c
  have part (j : ℕ) (hj : j ≤ n) : Range m t a (read (B*y+a) j) := by
    induction j with
    | zero =>
      rw [head_digit ha]
      intro col gap _ _ l u; omega
    | succ j ih =>
      rw [next_digit ha,q.get hj]
      apply Range.join (f j) _ (rows j hj)
      have h := ih (by omega)
      rw [eq,before_digit (show j < n from hj),p.get hj] at h
      exact h
  have h := part n le_rfl
  rwa [eq,last_digit p hb] at h

end SquareFold.Lane
