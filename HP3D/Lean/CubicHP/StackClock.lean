module

public import CubicHP.StackUnary

/-! Counted iteration with the original input, current index, remaining steps and accumulator. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open NPComplete.CookLevin Polynomial

def clock (x : Tape) (n : ℕ) (a : ℕ → Tape) (i : ℕ) :=
  if i ≤ n then pairBits x (pairBits (unary i) (pairBits (unary (n-i)) (a i)))
  else a n

theorem clock_size (x : Tape) (n : ℕ) (a : ℕ → Tape) {i : ℕ} (hi : i ≤ n) :
    (clock x n a i).length = 2*x.length + 2*n + (a i).length + 3 := by
  simp only [clock,hi,ite_true,pairBits_length,unary_length]
  omega

variable {U R : Type} {k : U → R} {x : U → Tape} {n : U → ℕ} {a : U → ℕ → Tape}

def argument (x : U → Tape) (a : U → ℕ → Tape) (u : U) (i : ℕ) :=
  pairBits (x u) (pairBits (unary i) (a u i))

def Advance (k : U → R) (x : U → Tape) (n : U → ℕ) (a : U → ℕ → Tape) :=
  Fast (fun v : Visit n => k v.1) (fun v => argument x a v.1 v.2.val)
    (fun v => a v.1 (v.2.val+1))

theorem clock_step (next : Advance k x n a) :
    Fast (fun v : Visit n => k v.1)
      (fun v => clock (x v.1) (n v.1) (a v.1) v.2.val)
      (fun v => tick (clock (x v.1) (n v.1) (a v.1)) (n v.1) v.2.val) := by
  let src := fun v : Visit n => clock (x v.1) (n v.1) (a v.1) v.2.val
  let key := fun v : Visit n => k v.1
  have h : Fast key src (fun v : Visit n =>
      pairBits (x v.1) (pairBits (unary v.2.val)
        (pairBits (unary (n v.1-v.2.val)) (a v.1 v.2.val)))) := by
    apply (Fast.refl key src).congr
    intro v
    simp [src,clock,Nat.le_of_lt_succ v.2.isLt]
  have i : Count key src (fun v => v.2.val) := h.second.first
  have left : Count key src (fun v => n v.1-v.2.val) := h.second.second.first
  have data := h.second.second.second
  have b := (h.first.pair (Fast.pair i data)).trans next
  have z := h.first.pair (Fast.pair i.succ (Fast.pair left.pred b))
  have t := left.pos
  apply (t.cons (t.guard z data)).congr
  rintro ⟨u,⟨j,hj⟩⟩
  dsimp only [tick]
  by_cases l : j < n u
  · have e : n u - j - 1 = n u - (j+1) := by omega
    simp [clock,l,show j+1 ≤ n u from l,e]
  · have e : j = n u := by omega
    subst j
    simp [clock]

end CubicHP.Machine.Stack
