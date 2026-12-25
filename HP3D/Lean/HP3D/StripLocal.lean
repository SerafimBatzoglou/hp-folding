module

public import HP3D.StripRestart

/-! The two basic strip charges and the six remaining affine invoices depend on five consecutive flags. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Train

def localSteep : Flags → ℤ
  | [] => 0
  | x::f => charge .steep x f

def localPlain : Flags → ℤ
  | [] => 0
  | false::_ => 920
  | true::f => charge .plain true f

theorem four_tail {w : Flags} (h : w.length=3) :
    ∃ a b c : Bool, w=[a,b,c] := by
  match w with
  | [a,b,c] => exact ⟨a,b,c,rfl⟩
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at h

theorem steep_charge : LocalCharge (bill .steep) localSteep := by
  intro x w y f h
  obtain ⟨a,b,c,rfl⟩ := four_tail h
  cases x <;> simp [bill,localSteep,steep_zero,one_after]

theorem plain_charge : LocalCharge Dense.basic localPlain := by
  intro x w y f h
  obtain ⟨a,b,c,rfl⟩ := four_tail h
  cases x <;> simp [Dense.basic,localPlain,one_after]

end Train

namespace Affine

def first : Terms → Flags → ℤ
  | [], _ => 0
  | (c,p)::l, f => (if probe p f then c else 0) + first l f

theorem total_first (l : Terms) (x a b c y : Bool) (f : Flags) :
    total l (x::a::b::c::y::f) = first l [x,a,b,c,y] + total l (a::b::c::y::f) := by
  induction l with
  | nil => simp [total,first]
  | cons t l ih =>
    obtain ⟨d,p⟩ := t
    rw [total,hits,first,total,ih]
    simp only [probe,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
    by_cases e : p x a b c y = true <;> simp [e] <;> ring

def Invoice.localCost (q : Invoice) (f : Flags) :=
  q.base + (if f.head?=some true then 0 else 200) + first q.parts f

theorem Invoice.exact_ask {q : Invoice} (h : q.d=200) (f : Flags) :
    q.ask f = 200*(f.length:ℤ)-200*f.count true + q.raw f := by
  rw [Invoice.ask,h]
  norm_num
  omega

theorem Invoice.local_charge {q : Invoice} (h : q.d=200) :
    Train.LocalCharge q.ask q.localCost := by
  intro x w y f v
  obtain ⟨a,b,c,rfl⟩ := Train.four_tail v
  rw [exact_ask h,exact_ask h]
  simp only [List.cons_append,List.nil_append,raw,total_first,localCost]
  cases x <;> simp [List.count_cons] <;> ring

end Affine

end Detour.Library
end HP3D.Profile.Runs.Strip
