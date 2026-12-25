module

public import FccHP.EffectiveSearch

/-! Exact primitive recursive interpolation on positive rational increments. -/
@[expose] public section
namespace FccHP.Effective
open Threshold
variable {X : Type} [Primcodable X] {b : ℕ}

open Primrec

def interpolate (x a b c d : Fr) := plus c (times (minus x a) (times (minus d c) (inv (minus b a))))

def transform (f g : Breaks) (x : Fr) :=
  let i := find f x
  if fits f x 0 then interpolate x (f (i+1)) (f i) (g (i+1)) (g i)
  else plus (g 0) (minus x (f 0))

theorem map_pr {f g : Breaks} (p : Primrec f) (q : Primrec g) : Primrec (transform f g) := by
  have i := find_pr p
  have j := succ.comp i
  have u : PrimrecPred (fun x => fits f x 0) := le_pr.comp .id (const (f 0))
  exact Primrec.ite u (sum_pr.comp (q.comp j)
    (mul_pr.comp (sub_pr.comp .id (p.comp j)) (mul_pr.comp
      (sub_pr.comp (q.comp i) (q.comp j)) (inv_pr.comp (sub_pr.comp (p.comp i) (p.comp j))))))
    (sum_pr.comp (const (g 0)) (sub_pr.comp .id (const (f 0))))

theorem map_ok {f g : Breaks} {s t : Ladder} (hf : Represents f s) (hg : Represents g t)
    {x : Fr} {u : ℚ} (h : Rep x u) (p : 0 < u) :
    Rep (transform f g x) (s.convert t u) := by
  by_cases a : fits f x 0
  · have h₁ := band h p hf ((h.le_iff (hf 0)).mp a)
    rw [transform,ite_eq_left a,s.low t h₁]
    simp only [Ladder.part,Threshold.line,div_eq_mul_inv]
    have bs := s.down (Nat.lt_succ_self (find f x))
    have bt := t.down (Nat.lt_succ_self (find f x))
    exact (hg _).add ((h.sub (hf _) h₁.1.le).mul
      (((hg _).sub (hg _) bt.le).mul (((hf _).sub (hf _) bs.le).reciprocal (sub_pos.mpr bs))))
  have lt := lt_of_not_ge (fun q => a ((h.le_iff (hf 0)).mpr q))
  rw [transform,ite_eq_right a,s.high t lt]
  exact (hg 0).add (h.sub (hf 0) lt.le)

end FccHP.Effective
