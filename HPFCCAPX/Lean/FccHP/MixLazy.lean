module

public import FccHP.MixBlend

/-! Half holding probability turns a lower bound on edge differences into a norm contraction. -/
@[expose] public section
namespace FccHP.Mix
open Expander
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]

omit [Fintype X] in
theorem midpoint [Nonempty I] (P : Equiv.Perm (X × I)) (f : X → ℚ) (x : X) :
    walk (stay P) f x = avg (fun i => (f x + f (P (x,i)).1)/2) := by
  unfold walk
  rw [avg_prod,avg_bool]
  change (avg (fun i => f (P (x,i)).1) + avg (fun _ : I => f x))/2 = _
  simp only [div_eq_mul_inv,mul_comm _ (2:ℚ)⁻¹,avg_scale,avg_add,avg_const]
  ring

theorem jensen [Nonempty I] (P : Equiv.Perm (X × I)) (f : X → ℚ) :
    energy (walk (stay P) f) ≤ energy (fun e : X × I => (f e.1 + f (P e).1)/2) := by
  unfold energy
  rw [avg_prod]
  apply avg_le
  intro x
  rw [midpoint]
  exact avg_sq _

theorem split [Nonempty I] (P : Equiv.Perm (X × I)) (f : X → ℚ) :
    4*energy (fun e : X × I => (f e.1 + f (P e).1)/2) + gap P f = 4*energy f := by
  let g := fun e : X × I => f e.1
  have p : 4*energy (fun e : X × I => (f e.1 + f (P e).1)/2) + gap P f =
      2*energy g + 2*energy (fun e => g (P e)) := by
    unfold gap energy g
    rw [← avg_scale,← avg_add,← avg_scale,← avg_scale,← avg_add]
    apply congrArg avg
    funext e
    ring
  rw [p,perm_energy,lifted]
  ring

theorem contraction [Nonempty I] {P : Equiv.Perm (X × I)} {b : ℚ} (pos : 0 < b)
    (h : Bound P b) : Contracts (stay P) (1-1/(4*b)) := by
  intro f m
  rw [sub_mul,one_mul,div_mul_eq_mul_div,one_mul,le_sub_comm]
  rw [div_le_iff₀ (by positivity)]
  have e : gap P f ≤ 4 * (energy f - energy (walk (stay P) f)) := by
    linarith only [jensen P f,split P f]
  exact (h f m).trans ((mul_le_mul_of_nonneg_left e pos.le).trans_eq (by ring))

end FccHP.Mix
