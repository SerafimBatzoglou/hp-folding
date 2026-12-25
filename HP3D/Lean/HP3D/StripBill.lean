module

public import HP3D.StripRenew

/-! Reorient the run adjustment toward the future. The bill of a prefix uses the actual unconsumed suffix even when the cut falls inside a run. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour.Library
namespace Train

def lead : Flags → ℕ
  | [] => 1
  | true::_ => 1
  | false::f => lead f + 1

theorem lead_pos (f : Flags) : 1 ≤ lead f := by
  match f with
  | [] | true::_ => exact le_rfl
  | false::_ => rw [lead]; omega

def charge (k : Kind) : Bool → Flags → ℤ
  | false, f => (k.base:ℤ)+200 + k.bonus (lead f+1) - k.bonus (lead f)
  | true, f => (k.base:ℤ)-k.gap - if nonsingle (lead f) then k.change else 0

def bill (k : Kind) : Flags → ℤ
  | [] => 0
  | x::f => charge k x f + bill k f

def due (k : Kind) : Flags → Flags → ℤ
  | [], _ => 0
  | x::u, t => charge k x (u++t) + due k u t

theorem cut (k : Kind) (u t : Flags) : bill k (u++t) = due k u t + bill k t := by
  induction u with
  | nil => simp [due]
  | cons x u h => rw [List.cons_append,bill,due,h,add_assoc]

theorem balance (k : Kind) (m : ℕ) (f : Flags) :
    target k m f = bill k f + lastCharge k (m+lead f-1) - k.bonus (lead f) := by
  induction f generalizing m with
  | nil => simp [target,bill,lead,k.small 1 (by omega)]
  | cons x f h =>
    cases x with
    | false =>
      rw [target,bill,charge,lead,h (m+1),
        show m+1+lead f-1=m+(lead f+1)-1 by omega]
      ring
    | true =>
      rw [target,bill,charge,lead,h 1,k.small 1 (by omega),
        show m+1-1=m by omega,show 1+lead f-1=lead f by omega]
      unfold lastCharge
      ring

theorem bill_exact (k : Kind) (f : Flags) :
    target k 1 f = bill k f - if nonsingle (lead f) then k.change else 0 := by
  rw [balance,show 1+lead f-1=lead f by omega,lastCharge]
  ring

theorem bill_iff (k : Kind) : Pays (bill k) ↔ Coverage k := by
  constructor
  · intro h
    apply h.coverage (B:=0)
    intro f
    rw [bill_exact]
    split <;> omega
  intro h
  apply Pays.weaken (F:=target k 1) (B:=k.change) h
  intro f
  rw [bill_exact]
  split <;> omega

theorem steep_zero (f : Flags) : charge .steep false f = 944 := by
  simp [charge,Kind.base,Kind.bonus]

theorem one_after (k : Kind) (f : Flags) :
    charge k true f =
      (k.base:ℤ)-k.gap - if f.head?=some false then k.change else 0 := by
  match f with
  | [] | true::_ => simp [charge,lead,nonsingle]
  | false::t =>
    have h := lead_pos t
    simp [charge,lead,nonsingle,show 2 ≤ lead t+1 by omega]

end Train
end Detour.Library

end HP3D.Profile.Runs.Strip
