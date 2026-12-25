module

public import HP3D.StripGoal

/-! One zero-run charge dominates both SIX offers. Pay a full 288 per trailing zero so that a cut through an unfinished run is always affordable. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour.Library.Six

def closed (z : ℕ) := max (288*z-1184) (275*z-1080)

def tally : ℕ → Flags → ℕ
  | z, [] => 288*z
  | z, false::t => tally (z+1) t
  | z, true::t => closed z + tally 0 t

def due (f : Flags) := tally 0 f

theorem start_one (f : Flags) : due (true::f) = due f := by
  rw [due,tally,show closed 0=0 by decide,zero_add]; rfl

theorem pending (z : ℕ) (f : Flags) : tally z f ≤ 288*z + due f := by
  suffices ∀ n, tally (n+z) f ≤ 288*z + tally n f by simpa [due] using this 0
  induction f with
  | nil => intro n; simp [tally,mul_add,add_comm]
  | cons x f ih =>
    intro n
    cases x
    · rw [tally,tally,show n+z+1=n+1+z by omega]
      exact ih _
    rw [tally,tally]
    unfold closed
    omega

theorem cut (u t : Flags) : due (u++t) ≤ due u + due t := by
  suffices ∀ n, tally n (u++t) ≤ tally n u + due t from this 0
  induction u with
  | nil => intro n; simpa [tally] using pending n t
  | cons x u ih =>
    intro n
    cases x
    · rw [List.cons_append,tally,tally]; exact ih _
    rw [List.cons_append,tally,tally,add_assoc]
    exact Nat.add_le_add_left (ih _) _

theorem bound (f : Flags) : due f ≤ 288*f.length := by
  induction f with
  | nil => exact le_rfl
  | cons x f ih =>
    rw [List.length_cons]
    cases x
    · change tally 1 f ≤ _
      have := pending 1 f
      omega
    rw [start_one]
    omega

structure Tariff where
  a : ℤ
  b : ℤ
  hi : a ≤ 288
  ok : ∀ z : ℕ, a*z-b ≤ closed z

def first : Tariff := ⟨288,1184,le_rfl,by intro z; unfold closed; omega⟩
def second : Tariff := ⟨275,1080,by decide,by intro z; unfold closed; omega⟩

namespace Tariff
open Affine
variable (q : Tariff)

def refund (z : ℕ) : ℤ := if z=1 ∨ z=2 then q.b-q.a*z else 0

def ahead : ℕ → Flags → ℤ
  | _, [] => 0
  | z, true::_ => q.refund z
  | z, false::f => ahead (z+1) f

def charge (f : Flags) : ℤ :=
  q.a*((f.length:ℤ)-Affine.hits g5 f) - q.b*Affine.hits r5 f +
    (q.b-q.a)*Affine.hits y5 f + (q.b-2*q.a)*Affine.hits u5 f

theorem refund_eq (f : Flags) : q.ahead 0 f =
    (if probe y5 (true::f) then q.b-q.a else 0) +
    (if probe u5 (true::f) then q.b-2*q.a else 0) := by
  have no (t : Flags) (z : ℕ) (h : 3 ≤ z) : q.ahead z t = 0 := by
    induction t generalizing z with
    | nil => rfl
    | cons x t ih =>
      cases x
      · exact ih (z+1) (by omega)
      rw [ahead,refund,ite_eq_right (by omega)]
  match f with
  | [] | true::_ | [false] | false::true::_ | [false,false] | false::false::true::_ =>
    simp [probe,y5,u5,ahead,refund,mul_comm q.a (2:ℤ)]
  | false::false::false::t =>
    change q.ahead 3 t = _
    rw [no t 3 le_rfl]
    simp [probe,y5,u5]

theorem add_one (f : Flags) : q.charge (true::f) = q.charge f + q.ahead 0 f := by
  rw [refund_eq]
  simp only [charge,List.length_cons,Affine.hits,show probe g5 (true::f)=true by rfl,
    show probe r5 (true::f)=false by rfl,ite_true,Bool.false_eq_true,ite_false]
  split_ifs <;> push_cast <;> ring

theorem add_zero (f : Flags) : q.charge (false::f) =
    q.charge f + q.a - if f.head?=some true then q.b else 0 := by
  have h : probe r5 (false::f) = true ↔ f.head?=some true := by
    cases f <;> simp [probe,r5]
  simp only [charge,List.length_cons,Affine.hits,show probe g5 (false::f)=false by rfl,
    show probe y5 (false::f)=false by rfl,show probe u5 (false::f)=false by rfl,h,
    Bool.false_eq_true,ite_false]
  split <;> push_cast <;> ring

end Tariff
end Detour.Library.Six

end HP3D.Profile.Runs.Strip
