module

public import FccHP.EffectiveFraction

/-! Primitive recursive arithmetic on the pairs, without reduction or unbounded minimization. -/
@[expose] public section
namespace FccHP.Effective
open Threshold
variable {X : Type} [Primcodable X] {b : ℕ}

open Primrec

theorem sum_pr : Primrec₂ plus :=
  pair (nat_add.comp (nat_mul.comp (fst.comp fst) (snd.comp snd))
    (nat_mul.comp (fst.comp snd) (snd.comp fst))) (nat_mul.comp (snd.comp fst) (snd.comp snd))

theorem sub_pr : Primrec₂ minus :=
  pair (nat_sub.comp (nat_mul.comp (fst.comp fst) (snd.comp snd))
    (nat_mul.comp (fst.comp snd) (snd.comp fst))) (nat_mul.comp (snd.comp fst) (snd.comp snd))

theorem mul_pr : Primrec₂ times :=
  pair (nat_mul.comp (fst.comp fst) (fst.comp snd)) (nat_mul.comp (snd.comp fst) (snd.comp snd))

theorem inv_pr : Primrec inv := pair snd fst

theorem le_pr : PrimrecRel le :=
  nat_le.comp (nat_mul.comp (fst.comp fst) (snd.comp snd))
    (nat_mul.comp (fst.comp snd) (snd.comp fst))

def dyadic (i : ℕ) : Fr := (1,2^i)
theorem dyadic_pr : Primrec dyadic := pair (const 1) pow_two

theorem dyadic_rep (i : ℕ) : Rep (dyadic i) (small i) := by
  simp [dyadic,Rep,val,small]

def leftEdge (b : ℕ) (i : ℕ) : Fr := Nat.casesOn i (b,1) dyadic

def rightEdge (b : ℕ) (i : ℕ) : Fr :=
  Nat.casesOn i (2,2^precision b 0) (fun j => dyadic (precision b j))

theorem left_pr (b : ℕ) : Primrec (leftEdge b) := nat_casesOn₁ _ dyadic_pr

theorem right_pr (b : ℕ) : Primrec (rightEdge b) := nat_casesOn₁ _ (dyadic_pr.comp (precision_pr b))

theorem left_rep (h : 2 ≤ b) (i : ℕ) : Rep (leftEdge b i) ((src b h).edge i) := by
  cases i with
  | zero => simp [leftEdge,Rep,val,src]
  | succ i => exact dyadic_rep i

theorem double_rep (i : ℕ) : Rep (2,2^i) (2*small i) := by
  simp [Rep,val,small,div_eq_mul_inv]

theorem right_rep (b i : ℕ) : Rep (rightEdge b i) ((dst b).edge i) := by
  cases i with
  | zero => exact double_rep (precision b 0)
  | succ i => exact dyadic_rep _

end FccHP.Effective
