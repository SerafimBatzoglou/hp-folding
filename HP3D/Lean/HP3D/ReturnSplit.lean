module

public import HP3D.ReturnProbe

/-! A two-way or three-way test on one coordinate. All continuation values may depend on the untested coordinates. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


noncomputable section

variable {ι β : Type}

variable [DecidableEq ι] [Fintype ι] [Fintype β] [Nonempty β]

def Clear (j : ι) (q : (ι → β) → ℝ) :=
  ∀ (x : ι → β) (b : β), q (Function.update x j b) = q x

omit [Nonempty β] in
theorem difference (f g : (ι → β) → ℝ) :
    expect (fun x => f x - g x) = expect f - expect g := by
  simp only [expect,sum_sub_distrib,sub_div]

theorem clear_two (j : ι) (p : β → Bool) {f g : (ι → β) → ℝ}
    (a : Clear j f) (b : Clear j g) :
    expect (fun x : ι → β => if p (x j) then g x else f x) =
      (1-frequency p)*expect f + frequency p*expect g := by
  have e := expect.factor j (hit p) (fun x => g x-f x)
    (fun x u => by rw [a x u,b x u])
  have eq (x : ι → β) : (if p (x j) then g x else f x) =
      f x + hit p (x j)*(g x - f x) := by
    cases z : p (x j) <;> simp [hit,z]
  simp only [eq,expect.add,e,difference,frequency]
  ring

theorem clear_three (j : ι) (p q : β → Bool) (pq : ∀ u, q u = true → p u = true)
    {f g h : (ι → β) → ℝ} (a : Clear j f) (b : Clear j g) (c : Clear j h) :
    expect (fun x : ι → β => if p (x j) then (if q (x j) then h x else g x) else f x) =
      (1-frequency p)*expect f + (frequency p-frequency q)*expect g + frequency q*expect h := by
  have d := expect.factor j (hit q) (fun x => h x-g x)
    (fun x u => by rw [b x u,c x u])
  have eq (x : ι → β) : (if p (x j) then (if q (x j) then h x else g x) else f x) =
      (if p (x j) then g x else f x) + hit q (x j)*(h x-g x) := by
    by_cases z : q (x j) = true
    · simp [z,pq _ z,hit]
    simp [z,hit]
  simp only [eq,expect.add,d,difference,clear_two j p a b]
  unfold frequency
  ring

theorem condition (j : ι) (q : (ι → β) → ℝ) :
    expect q = expect (fun b => expect (fun x => q (Function.update x j b))) := by
  let f : (ι → β) × β → ℝ := fun x => q x.1
  have e : expect f = expect (fun x => f (expect.swap j x)) :=
    congrArg (fun y => y / (Fintype.card ((ι → β) × β) : ℝ))
      (Equiv.sum_comp (expect.swap j) f).symm
  rw [expect.prod,expect.prod] at e
  simp only [f,expect.const,expect.swap,Equiv.coe_fn_mk] at e
  rw [e]
  simp only [expect,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]
  ring

end

end HP3D.Profile.Runs.Returns
