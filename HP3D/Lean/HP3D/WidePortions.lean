module

public import HP3D.WideTransfer

/-! Check partial sums independently and reassemble the full packed cubic with its exact bound. -/
@[expose] public section
namespace HP3D.Wide.Tensor
open Finset


def chunks : List ℕ → ℕ
  | [] => 0
  | x::xs => x + (chunks xs <<< 8192)

def batch (k n : ℕ) (p : Table) (b : Block) :=
  let a := dot (store k n) (p.flatMap orbit)
  decide (a.bound = b.bound) && decide (a.data = b.data)

variable {k n : ℕ} {p : Table} {x y : Block}

theorem batch_eq : batch k n p x ↔ dot (store k n) (p.flatMap orbit) = x := by
  unfold batch
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  generalize dot _ _ = t
  cases t
  cases x
  simp [and_comm]

theorem dot_append (k n : ℕ) (p q : Table) : dot (store k n) (p++q) =
    (dot (store k n) p).plus (dot (store k n) q) := by
  induction p with
  | nil => simp [dot,Block.plus]
  | cons a p ih =>
    obtain ⟨j,c⟩ := a
    simp only [List.cons_append,dot,ih,Block.plus,add_assoc]

theorem together {m : ℕ} (a : batch k n (p.take m) x) (b : batch k n (p.drop m) y) :
    batch k n p (x.plus y) := by
  rw [batch_eq] at *
  rw [← List.take_append_drop m p,List.flatMap_append,dot_append,a,b]

theorem end_test (a : batch k n p x) (h : x.check k (n*n*n)) :
    test k n (p.flatMap orbit) := by
  rw [test,batch_eq.mp a]
  exact h

def atoms (p : Table) (f : ℕ → Form) (d : List Deduction) (s : List Square) :=
  (p ++ s.map (charge f)) ++ d.map (deduct f)

theorem conclude {f : ℕ → Form} {d : List Deduction} {s : List Square}
    (a : batch k n (atoms p f d s) x) (h : x.check k (n*n*n)) :
    squared k n p f d s := end_test a h

end HP3D.Wide.Tensor
