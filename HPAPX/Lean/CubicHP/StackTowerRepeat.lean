module

public import CubicHP.StackTowerLaws

/-! Repeat the same uniform field operation while retaining one fixed-width tape. -/
@[expose] public section
namespace CubicHP.Machine.Stack.BinaryTower

open NPComplete.CookLevin
variable {U R : Type} {k : U → R} {x y z : U → Tape} {d : U → ℕ}

def rounds (op : ℕ → Tape → Tape) (d : ℕ) (v : Tape) : ℕ → Tape
  | 0 => v
  | i+1 => op d (rounds op d v i)

structure Operation (op : ℕ → Tape → Tape) : Prop where
  len : ∀ d (v : Tape), v.length = 2^d → (op d v).length = 2^d
  call : ∀ {U R : Type} {k : U → R} {x y : U → Tape} {d : U → ℕ},
    Count k x d → Fast k x y → (∀ u, (y u).length = 2^d u) →
    Fast k x (fun u => op (d u) (y u))

variable {op : ℕ → Tape → Tape}

theorem Operation.size (p : Operation op) (d : ℕ) (v : Tape) (h : v.length = 2^d) (i : ℕ) :
    (rounds op d v i).length = 2^d := by
  induction i with
  | zero => exact h
  | succ i ih => exact p.len _ _ ih

theorem Operation.repeatFast (p : Operation op) {n : U → ℕ}
    (b : Count k x d) (c : Count k x n) (a : Fast k x y)
    (e : ∀ u, (y u).length = 2^d u) :
    Fast k x (fun u => rounds op (d u) (y u) (n u)) := by
  let s := fun u => rounds op (d u) (y u)
  have bound : RangeBound k x n s := by
    intro r
    obtain ⟨P,t⟩ := a.size r
    exact ⟨P,fun u key i _ => ((p.size _ _ (e u) i).trans (e u).symm).le.trans (t u key)⟩
  apply Fast.fold (a := s) c a bound
  exact p.call (b.atStep (s := s) n) (Advance.state k x n s) (fun v => p.size _ _ (e v.1) _)

def squareBits (d : ℕ) (v : Tape) := times d v v

theorem squareOp : Operation squareBits :=
  ⟨fun _ _ h => times_len _ _ _ h h,fun b a e => multiply b a a e e⟩

theorem inverseOp : Operation unshift :=
  ⟨unshift_len,fun b a e => unshiftFast b a e⟩

end CubicHP.Machine.Stack.BinaryTower
