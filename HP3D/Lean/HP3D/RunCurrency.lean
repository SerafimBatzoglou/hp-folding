module

public import HP3D.RunLinear

/-! Express the return price and the five band charges as signed integer formulas. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical
noncomputable section

open Formula

def Formula.read (p : Formula) : Price := fun i => p.price i / 2048000000

theorem fields (i : Gen) (h : i.Valid) :
    Formula.price (.field .one) i = H i ∧ Formula.price (.field .gap) i = G i ∧
    Formula.price (.field .group) i = R i ∧ Formula.price (.field .request) i = F i ∧
    Formula.price (.field .active) i = T i ∧ Formula.price (.field .fourth) i = D i ∧
    Formula.price (.field .col) i = full i ∧ Formula.price (.field .lost) i = blocked i := by
  cases i with
  | run m =>
    change 3 ≤ m at h
    simp [Formula.price,Formula.run,eval,z,Field.value,inRun,H,G,R,E,T,D,F,full,blocked,
      inside,outside,h,not_lt.mpr h,show m ≠ 0 by omega,show m ≠ 1 by omega,
      show m ≠ 2 by omega,Nat.cast_sub (show 2 ≤ m by omega)]
    by_cases a : 4 ≤ m <;> simp [a]
  | _ => norm_num [Formula.price,Formula.run,eval,z,Field.value,inRun,H,G,R,E,T,D,F,full,blocked,
      inside,outside]

structure Line where
  p : ℤ
  α : ℤ
  ρ : ℤ
  μ : ℤ
  β : ℤ
  η : ℤ

def Line.form (t : Line) : Formula :=
  (20480:ℤ) • (t.p • field .one - t.α • (field .gap + field .group) +
     t.ρ • field .group - t.μ • field .active + t.β • field .request - t.η • field .fourth)

def Line.money (t : Line) := line t.p t.α t.ρ t.μ t.β t.η
def Line.claim (t : Line) (z : Stats) := z.returnPrice t.p t.α t.ρ t.μ t.β t.η

theorem Line.spec (t : Line) (i : Gen) (h : i.Valid) :
    t.form.read i = t.money i := by
  obtain ⟨a,b,c,d,e,f,_,_⟩ := fields i h
  simp only [form,Formula.read,money,line,add_price,sub_price,mul_price,a,b,c,d,e,f,
    Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply]
  push_cast
  ring

def Fees.form (lo hi : ℕ) (c : Fees) : Formula :=
  (2048000000:ℤ) • (
    (c.a:ℤ) • (((1000:ℤ) - lo) • field .col - (1000:ℤ) • field .lost) +
    (c.b:ℤ) • ((1000:ℤ) • field .lost - ((1000:ℤ) - hi) • field .col) +
    (1000 * (c.g:ℤ)) • (field .gap - field .group) +
    (1000 * (c.r:ℤ)) • (field .group - field .active - field .request) +
    (1000 * (c.t:ℤ)) • (field .active - field .request))

theorem Fees.spec (lo hi : ℕ) (c : Fees) (i : Gen) (h : i.Valid) :
    (c.form lo hi).read i = charge lo hi c i := by
  obtain ⟨_,a,b,d,e,_,f,g⟩ := fields i h
  simp only [form,Formula.read,charge,leftFee,rightFee,add_price,sub_price,mul_price,a,b,d,e,f,g,
    Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply]
  push_cast
  ring

end
end HP3D.Profile.Runs
