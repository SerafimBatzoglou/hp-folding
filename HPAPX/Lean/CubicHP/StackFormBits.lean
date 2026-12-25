module

public import CubicHP.StackTowerIterates

/-! The homogeneous expression on tapes with its actual rescaling, two arguments and branch weights. -/
@[expose] public section
namespace CubicHP.Machine.Stack.BinaryTower

open NPComplete.CookLevin
variable {U R : Type} {k : U → R} {x y z : U → Tape} {d : U → ℕ}

variable {i j : U → ℕ}

def adjustBits (i j : ℕ) (a : Tape) :=
  rounds unshift (i+(j+1)) a (2^j-1)

def nextR (i : ℕ) (r s : Tape) := plus (squareBits i r) (squareBits i s)
def nextS (i : ℕ) (r s : Tape) := times i r s
def combine (i : ℕ) (r s a b : Tape) := plus (times i s a) (times i r b)

def form (i : ℕ) : ℕ → Tape → Tape → Tape → Tape
  | 0, z, _, _ => z
  | j+1, z, r, s =>
    let v := adjustBits i j z
    let a := nextR i r s
    let b := nextS i r s
    combine i r s (form i j (lo (i+j) v) a b) (form i j (hi (i+j) v) a b)

theorem adjust_size {i j : ℕ} {z : Tape} (e : z.length = 2^(i+(j+1))) :
    (lo (i+j) (adjustBits i j z)).length = 2^(i+j) ∧
    (hi (i+j) (adjustBits i j z)).length = 2^(i+j) :=
  lengths (inverseOp.size _ _ e _)

theorem next_size {i : ℕ} {r s : Tape} (p : r.length = 2^i) (q : s.length = 2^i) :
    (nextR i r s).length = 2^i ∧ (nextS i r s).length = 2^i := by
  refine ⟨?_,times_len _ _ _ p q⟩
  rw [nextR,plus,List.length_zipWith,squareOp.len _ _ p,squareOp.len _ _ q,min_self]

theorem form_size {i j : ℕ} {z r s : Tape} (e : z.length = 2^(i+j))
    (p : r.length = 2^i) (q : s.length = 2^i) :
    (form i j z r s).length = 2^i := by
  induction j generalizing z r s with
  | zero => exact e
  | succ j ih =>
    obtain ⟨l,h⟩ := adjust_size e
    obtain ⟨a,b⟩ := next_size p q
    have t := times_len _ _ _ q (ih l a b)
    have u := times_len _ _ _ p (ih h a b)
    simp only [form,combine,plus,List.length_zipWith,t,u,min_self]

end CubicHP.Machine.Stack.BinaryTower
