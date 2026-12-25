module

public import SquareHP.PrintJoins

/-! Additional stack programs on signed unary integers. The divisions
    are Euclidean, including the negative odd cases. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Signed
open SquareHP.Binary.IO
variable {U R : Type} {k : U → R} {x : U → Tape} {a b : U → ℤ}

theorem ofN {n : U → ℕ} (h : Count k x n) : Signed k x (fun u => (n u : ℤ)) :=
  diff h (Count.const k x 0) fun _ => by simp

theorem congr (h : Signed k x a) (e : ∀ u, a u = b u) : Signed k x b := funext e ▸ h

theorem minus (h : Signed k x a) : Signed k x (fun u => -a u) :=
  ⟨h.neg,h.pos.congr fun _ => by rw [neg_neg]⟩

theorem mul (h : Signed k x a) (l : Signed k x b) : Signed k x (fun u => a u * b u) := by
  apply diff ((h.pos.mul l.pos).add (h.neg.mul l.neg))
    ((h.pos.mul l.neg).add (h.neg.mul l.pos))
  intro u
  have decomp (z : ℤ) : z = (z.toNat : ℤ) - ((-z).toNat : ℤ) := by omega
  simp only [Nat.cast_add,Nat.cast_mul]
  calc
    _ = _ := congrArg₂ (· * ·) (decomp (a u)) (decomp (b u))
    _ = _ := by ring

theorem pow (h : Signed k x a) (e : ℕ) : Signed k x (fun u => a u ^ e) := by
  induction e with
  | zero => exact (const k x 1).congr fun _ => (pow_zero _).symm
  | succ e ih => exact (ih.mul h).congr fun _ => (pow_succ _ _).symm

theorem half (h : Signed k x a) : Signed k x (fun u => a u / 2) :=
  diff (divN h.pos 2) (divN h.neg.succ 2) fun _ => by omega

theorem quarter (h : Signed k x a) : Signed k x (fun u => a u / 4) :=
  diff (divN h.pos 4) (divN (h.neg.add (Count.const k x 3)) 4) fun _ => by omega

theorem choose {p : U → Prop} [∀ u, Decidable (p u)]
    (t : Fast k x (fun u => [decide (p u)])) (h : Signed k x a) (l : Signed k x b) :
    Signed k x (fun u => if p u then a u else b u) :=
  ⟨(pickN t h.pos l.pos).congr fun _ => by split <;> rfl,
   (pickN t h.neg l.neg).congr fun _ => by split <;> rfl⟩

theorem le (h : Signed k x a) (l : Signed k x b) :
    Fast k x (fun u => [decide (a u ≤ b u)]) := by
  apply ((h.pos.add l.neg).le (h.neg.add l.pos)).congr
  intro u
  simp only [List.cons.injEq,and_true,decide_eq_decide]
  omega

theorem sum_range {n : U → ℕ} (l : Count k x n) (d : U → ℕ → ℤ)
    (h : ∀ (V : Type) (f : V → U) (z : V → Tape) (i : ∀ v, Fin (n (f v))),
      Fast (fun v => k (f v)) z (fun v => x (f v)) →
      Count (fun v => k (f v)) z (fun v => (i v).val) →
      Signed (fun v => k (f v)) z (fun v => d (f v) (i v).val)) :
    Signed k x (fun u => ∑ j ∈ Finset.range (n u), d u j) :=
  (Signed.sum (f := fun u (i : Fin (n u)) => d u i.val) l h).congr
    (fun u => Fin.sum_univ_eq_sum_range (d u) (n u))

end CubicHP.Machine.Stack.Signed
