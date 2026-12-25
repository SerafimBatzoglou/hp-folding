module

public import FccHP.ScanLanguage

/-! A compositional polynomial bound for every term, including all intermediate evaluations. -/
@[expose] public section
namespace FccHP.Scan
open Format StepCode Protect
variable {w : Word} {u a : Data} {i j k : ℕ}

open Polynomial
namespace Term

noncomputable def poly (p : Polynomial ℕ) : Term → Polynomial ℕ
  | .num v => 1 + C v
  | .reg _ => 1 + p
  | .len _ => 1 + X
  | .bit _ x => 1 + 1 + x.poly p
  | .op _ x y =>
    let b := x.poly p
    let d := y.poly p
    1 + (1+b+d+b*d) + (b+d)
  | .loop _ x y =>
    let b := x.poly p
    let d := y.poly (p+b)
    1 + b*d + (b + b*(1+b*d+d))

theorem op_bound (o : Op) {x y b d : ℕ} (h : x ≤ b) (g : y ≤ d) :
    o.apply x y ≤ 1+b+d+b*d := by
  have e := Nat.mul_le_mul h g
  cases o <;> simp only [Op.apply,flag] <;> (try split) <;> omega

theorem uniform (u a : Data) (z : Term) (p : Polynomial ℕ) (e : Env)
    (h : ∀ j, e j ≤ p.eval (u.length+a.length)) :
    z.charge u a e ≤ (z.poly p).eval (u.length+a.length) := by
  induction z generalizing e p with
  | num v => simp [charge,eval,poly]
  | reg r => simpa [charge,eval,poly] using h r
  | len t => cases t <;> simp [charge,eval,poly]
  | bit t x ih =>
    have le : cell (if t then a else u) (x.eval u a e) ≤ 1 := by
      unfold cell
      cases ((if t then a else u)[x.eval u a e]?).getD false <;> decide
    simp only [charge,eval,poly,eval_add,eval_one]
    exact Nat.add_le_add (Nat.add_le_add_left le _) (ih p e h)
  | op o x y ix iy =>
    have b := ix p e h
    have d := iy p e h
    simp only [charge,eval,poly,eval_add,eval_mul,eval_one]
    exact Nat.add_le_add (Nat.add_le_add_left (op_bound o ((val_le _ _ _ _).trans b)
      ((val_le _ _ _ _).trans d)) _) (Nat.add_le_add b d)
  | loop r x y ix iy =>
    let n := u.length+a.length
    let b := (x.poly p).eval n
    let d := (y.poly (p+x.poly p)).eval n
    let l := x.eval u a e
    have xb : x.charge u a e ≤ b := ix p e h
    have lb : l ≤ b := (val_le _ _ _ _).trans xb
    have g (i : Fin l) : y.charge u a (Function.update e r i.val) ≤ d := by
      apply iy
      intro j
      rw [eval_add,Function.update_apply]
      split
      · exact (i.isLt.le.trans lb).trans (Nat.le_add_left _ _)
      exact (h j).trans (Nat.le_add_right _ _)
    have val : (loop r x y).eval u a e ≤ b*d := by
      rw [eval]
      refine le_trans (Finset.sum_le_sum (fun i _ => (val_le _ _ _ _).trans (g i))) ?_
      simpa [l] using Nat.mul_le_mul_right d lb
    rw [charge.eq_def]
    change 1 + _ + (x.charge _ _ _ + ∑ i : Fin l, _) ≤ _
    rw [poly]
    simp only [eval_add,eval_mul,eval_one]
    refine Nat.add_le_add (Nat.add_le_add_left val _) (Nat.add_le_add xb ?_)
    refine le_trans (Finset.sum_le_sum (fun i _ => Nat.add_le_add
      (Nat.add_le_add_left val _) (g i))) ?_
    simpa [d,b,n] using Nat.mul_le_mul_right (1+b*d+d) lb

end Term

end FccHP.Scan
