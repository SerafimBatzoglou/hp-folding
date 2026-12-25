module

public import HP3D.StripBurstHistory

/-! Executable tests on sparse lists of raw requests for the ordinary-row calculation. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Burst

structure Ticket where
  age : ℕ
  p : Bool
  j : ℕ
  r : ℤ

def owes (l : List Ticket) : Debt :=
  fun n p j r => Ticket.mk n p j r ∈ l

def recent (h : Flags) (n : ℕ) := h.drop (h.length-n)

def Ticket.carry (d : ℤ) (a b : Ticket) : Bool :=
  decide (a.age+1=b.age ∧ a.p=b.p ∧ a.j=b.j ∧ b.r+d≤a.r)

def Ticket.fund (t : Bool → List Shape) (h : Flags) (x : Bool) (d : ℤ)
    (a b : Ticket) : Bool :=
  match (t (!b.p))[a.j]?, (t b.p)[b.j]? with
  | some i, some j =>
    let u := recent h a.age
    decide (a.p=(!b.p) ∧ a.age ≤ h.length) && i.fits u &&
      (Deposit.mk a.p a.j u a.r).pays i j x d b.j b.r
  | _,_ => false

def test (t : Bool → List Shape) (h : Flags) (x : Bool) (d : ℤ)
    (l m : List Ticket) :=
  m.all fun b => if b.age=0 then l.any (fun a => a.fund t h x d b)
    else l.any (fun a => a.carry d b)

variable {t : Bool → List Shape} {h : Flags} {x y z : Bool}
    {d : ℤ} {l m : List Ticket}

theorem carries (a : test t h x d l m) : Waits d (owes l) (owes m) := by
  intro n p j r f
  have g := List.all_eq_true.mp a ⟨n+1,p,j,r⟩ f
  simp only [Nat.add_one_ne_zero,↓reduceIte] at g
  obtain ⟨⟨o,q,k,s⟩,e,y⟩ := List.any_eq_true.mp g
  simp only [Ticket.carry,decide_eq_true_eq,Nat.succ.injEq] at y
  obtain ⟨rfl,rfl,rfl,c⟩ := y
  exact ⟨s,e,c⟩

theorem funds (a : test t h x (bill10 x y z) l m) : Funds t h (owes l) (owes m) x y z := by
  intro p j r b f v
  have g := List.all_eq_true.mp a ⟨0,p,j,r⟩ f
  simp only [↓reduceIte] at g
  obtain ⟨⟨n,q,k,s⟩,e,Y⟩ := List.any_eq_true.mp g
  simp only [Ticket.fund,v] at Y
  cases m : (t (!p))[k]? with
  | none => simp [m] at Y
  | some i =>
    simp only [m,Bool.and_eq_true,decide_eq_true_eq] at Y
    obtain ⟨⟨⟨rfl,o⟩,c⟩,u⟩ := Y
    refine ⟨recent h n,k,s,i,m,⟨h.take (h.length-n),(List.take_append_drop ..).symm⟩,c,?_,u⟩
    have w : (recent h n).length=n := by rw [recent,List.length_drop];omega
    rw [w]
    exact e

theorem test_ok {h' : Flags} (b : Book t) (s : ∃ a, h++[x]=a++h')
    (a : test t h x (bill10 x y z) l m) :
    Supplies x y z (interpret t h (owes l)) (interpret t h' (owes m)) :=
  supplies b s (carries a) (funds a)

end Burst

end Detour.Library
end HP3D.Profile.Runs.Strip
