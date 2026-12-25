module

public import CubicHP.StackTowerZip

/-! Recursive actions of the generator and its inverse on tapes, with exact lengths. -/
@[expose] public section
namespace CubicHP.Machine.Stack.BinaryTower

open NPComplete.CookLevin
variable {U R : Type} {k : U → R} {x y z : U → Tape} {d : U → ℕ}

def lo (d : ℕ) (a : Tape) := a.take (2^d)
def hi (d : ℕ) (a : Tape) := a.drop (2^d)

theorem lengths {d : ℕ} {a : Tape} (h : a.length = 2^(d+1)) :
    (lo d a).length = 2^d ∧ (hi d a).length = 2^d := by
  simp only [lo,hi,List.length_take,List.length_drop,h,Nat.pow_succ]
  omega

def shift : ℕ → Tape → Tape
  | 0, a => a
  | d+1, a => hi d a ++ plus (lo d a) (shift d (hi d a))

def unshift : ℕ → Tape → Tape
  | 0, a => a
  | d+1, a => plus (hi d a) (shift d (lo d a)) ++ lo d a

theorem shift_len (d : ℕ) (a : Tape) (h : a.length = 2^d) :
    (shift d a).length = 2^d := by
  induction d generalizing a with
  | zero => exact h
  | succ d ih =>
    obtain ⟨l,r⟩ := lengths h
    rw [shift,List.length_append,plus,List.length_zipWith,ih _ r,l,r,min_self,pow_succ,mul_two]

theorem unshift_len (d : ℕ) (a : Tape) (h : a.length = 2^d) :
    (unshift d a).length = 2^d := by
  cases d with
  | zero => exact h
  | succ d =>
    obtain ⟨l,r⟩ := lengths h
    rw [unshift,List.length_append,plus,List.length_zipWith,shift_len _ _ l,l,r,min_self,pow_succ,mul_two]

theorem halve (a : Fast k x y) (n : Count k x d) (eq : ∀ u, (y u).length = 2^(d u+1)) :
    Fast k x (fun u => lo (d u) (y u)) ∧ Fast k x (fun u => hi (d u) (y u)) :=
  ⟨a.take (halfCount a n eq),a.discard (halfCount a n eq)⟩

end CubicHP.Machine.Stack.BinaryTower
