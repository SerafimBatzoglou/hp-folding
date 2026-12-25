module

public import FccHP.MixPorts

/-! Averaging the forward and inverse gaps preserves the gap exactly. -/
@[expose] public section
namespace FccHP.Mix
open Expander
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]

theorem avg_bool (f : Bool → ℚ) : avg f = (f true + f false)/2 := by
  rw [avg,Fintype.expect_eq_sum_div_card,Fintype.sum_bool,Fintype.card_bool]
  norm_num

theorem branches (f : X × Bool × I → ℚ) :
    avg f = (avg (fun e => f (tag true e)) + avg (fun e => f (tag false e)))/2 := by
  rw [avg_prod,avg_prod (fun e => f (tag true e)),avg_prod (fun e => f (tag false e))]
  simp only [avg_prod,avg_bool,tag,div_eq_mul_inv,mul_comm _ (2:ℚ)⁻¹,avg_scale,avg_add]

theorem gap_blend (P Q : Equiv.Perm (X × I)) (f : X → ℚ) :
    gap (blend P Q) f = (gap P f + gap Q f)/2 := by
  unfold gap energy
  rw [branches]
  rfl

theorem gap_symm (P : Equiv.Perm (X × I)) (f : X → ℚ) : gap P.symm f = gap P f := by
  unfold gap energy
  rw [← avg_equiv P (fun e => (f e.1 - f (P.symm e).1)^2)]
  simp only [Equiv.symm_apply_apply]
  exact congrArg avg (funext fun i => by ring)

theorem gap_turn (P : Equiv.Perm (X × I)) (f : X → ℚ) : gap (turn P) f = gap P f := by
  have t : gap (turn P) f = (gap P f + gap P.symm f)/2 := by
    unfold gap energy
    rw [branches]
    rfl
  rw [t,gap_symm]
  ring

theorem enhance {P : Equiv.Perm (X × I)} {b : ℚ} (hb : 0 ≤ b) (h : Bound P b)
    (Q : Equiv.Perm (X × I)) : Bound (turn (blend P Q)) (2*b) := by
  intro f m
  rw [gap_turn,gap_blend]
  have t : 0 ≤ gap Q f := nonneg _
  linarith only [h f m,mul_nonneg hb t]

end FccHP.Mix
