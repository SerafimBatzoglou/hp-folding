module

public import FccHP.SeriesBranch

/-! Extract the two components of a flattened finite index by counting multiples. -/
@[expose] public section
namespace FccHP.Series
open Scan NPComplete.CookLevin
open Format (Data)
variable {S T : Type} {b c d k l m n : ℕ}

variable {C : Context S} {f : S → ℕ}

theorem quotient (n : ℕ) (h : 0 < d) :
    (∑ i : Fin n, flag ((i.val+1)*d ≤ n)) = n/d := by
  refine Eq.trans ?_ (Stream.count n _ (Nat.div_le_self n d))
  apply Finset.sum_congr rfl
  intro i _
  exact if_congr (Nat.le_div_iff_mul_le h).symm rfl rfl

theorem Num.divConst (p : Num C b f) (h : 0 < d) :
    Num C (max b 1+3) (fun s => f s/d) := by
  have z := (index C f).add (const _ 1)
  have a := p.sum ((z.mul (const _ d)).le (p.lift f))
  exact (a.widen (by omega : _ ≤ max b 1+3)).congr fun s => quotient (f s) h

theorem Num.modConst (p : Num C b f) (h : 0 < d) :
    Num C (max b 1+4) (fun s => f s%d) := by
  have a := p.sub ((p.divConst h).mul (const _ d))
  refine (a.widen (by omega : _ ≤ max b 1+4)).congr ?_
  intro s
  rw [Nat.mod_eq_sub_mul_div,Nat.mul_comm]
end FccHP.Series
