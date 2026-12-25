module

public import CubicHP.StackTowerActions

/-! The four products in a quadratic multiplication and the exact length of their recombination. -/
@[expose] public section
namespace CubicHP.Machine.Stack.BinaryTower

open NPComplete.CookLevin
variable {U R : Type} {k : U → R} {x y z : U → Tape} {d : U → ℕ}

def leftPart (d : ℕ) (a : Tape) (j : Fin 4) : Tape :=
  if j.val < 2 then lo d a else hi d a

def rightPart (d : ℕ) (a : Tape) (j : Fin 4) : Tape :=
  if j.val % 2 = 0 then lo d a else hi d a

theorem left_len {d : ℕ} {a : Tape} (e : a.length = 2^(d+1)) (j : Fin 4) :
    (leftPart d a j).length = 2^d := by
  rw [leftPart]; split <;> first | exact (lengths e).1 | exact (lengths e).2

theorem right_len {d : ℕ} {a : Tape} (e : a.length = 2^(d+1)) (j : Fin 4) :
    (rightPart d a j).length = 2^d := by
  rw [rightPart]; split <;> first | exact (lengths e).1 | exact (lengths e).2

def join (d : ℕ) (w : Fin 4 → Tape) :=
  plus (w 0) (w 3) ++ plus (plus (w 1) (w 2)) (shift d (w 3))

def times : ℕ → Tape → Tape → Tape
  | 0, a, b => List.zipWith (· && ·) a b
  | d+1, a, b => join d fun j => times d (leftPart d a j) (rightPart d b j)

theorem times_len (d : ℕ) (a b : Tape) (e : a.length = 2^d) (f : b.length = 2^d) :
    (times d a b).length = 2^d := by
  induction d generalizing a b with
  | zero => rw [times,List.length_zipWith,e,f,min_self]
  | succ d ih =>
    have z (j : Fin 4) := ih _ _ (left_len e j) (right_len f j)
    rw [times,join,List.length_append,plus,plus,plus,List.length_zipWith,List.length_zipWith,
      List.length_zipWith,shift_len _ _ (z 3),z,z,z,z,min_self,min_self,pow_succ,mul_two]

theorem joinFast {w : U → Fin 4 → Tape} (n : Count k x d)
    (p : ∀ j, Fast k x (fun u => w u j)) (e : ∀ u j, (w u j).length = 2^d u) :
    Fast k x (fun u => join (d u) (w u)) := by
  have low := addFast (p 0) (p 3) (fun u => (e u 0).trans (e u 3).symm)
  have cross := addFast (p 1) (p 2) (fun u => (e u 1).trans (e u 2).symm)
  have tail := shiftFast n (p 3) (fun u => e u 3)
  exact low.append (addFast cross tail (fun u => by
    rw [plus,List.length_zipWith,shift_len _ _ (e u 3),e,e,min_self]))

end CubicHP.Machine.Stack.BinaryTower
