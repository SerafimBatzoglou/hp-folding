module

public import HP3D.StripFlexPair
public import HP3D.StripFlexTriples

/-! Numerical suffix checks for unchanged rows, doubled exits and three-level crossings. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Flex
open Train Burst

open Burst.Lane

def Light (t : Bool → List Burst.Shape) :=
  ∀ p, (t p).all (fun s => decide (s.base≤384)) = true

theorem light : Light Burst.Data.side := by
  intro p
  cases p <;> decide +kernel

def matchesAt (n shift bits : ℕ) (h : Tape) :=
  let v := h.v%2^n
  decide (n ≤ h.n ∧ v%2^shift=0) && bits.testBit (v/2^shift)

def prev (h : Tape) : Tape := ⟨h.n-1,h.v/2⟩
def newest (h : Tape) := decide (h.v%2=1)
def netLast (h : Tape) (x : Bool) := (plainCost [newest h,x]:ℤ)-1

variable {t : Bool → List Burst.Shape} {s : Burst.Shape} {p : Bool} {a : ℕ} {h : Tape}
  {r : Sheet}

theorem Light.lim (g : Light t) (m : (t p)[a]?=some s) : s.base≤384 :=
  of_decide_eq_true (List.all_eq_true.mp (g p) _ (List.mem_of_getElem? m))

theorem takesUsual (g : s.checked) (e : s.base≤384)
    (l : r.n=s.n) (m : r.shift=s.shift) (k : r.bits=s.bits)
    (c : r.recognize h) (x : Bool) : Takes h x s s r.n 0 := by
  obtain ⟨u,b,f⟩ := Sheet.matching l m k c
  obtain ⟨j,w,v⟩ := Burst.Shape.valid g f
  simp only [Burst.Shape.checked,decide_eq_true_eq] at g
  exact ⟨u,b,by omega,ordinary g.1 j w v (by omega) x⟩

theorem takesLast (g : s.checked) (e : s.base≤384)
    (l : r.n=s.n) (m : r.shift=s.shift) (k : r.bits=s.bits)
    (w : 0<h.n) (c : r.recognize (prev h)) (x : Bool) :
    Takes h x s s (r.n+1) (netLast h x) := by
  obtain ⟨u,⟨b,t⟩,f⟩ := Sheet.matching l m k c
  have y : h.flags=(prev h).flags++[newest h] := by
    unfold Tape.flags prev newest
    dsimp
    conv => lhs;rw [← Nat.sub_add_cancel w,Lane.word]
  refine ⟨u++[newest h],⟨b,by rw [y,t,List.append_assoc]⟩,?_,lastPair g e f _ _⟩
  simp only [Burst.Shape.fits,decide_eq_true_eq,Bool.and_eq_true] at f
  rw [List.length_append,List.length_singleton,l,f.1.1]

theorem takesCross {c : Crossing} (g : c ∈ triples)
    (a : matchesAt c.actual.n c.actual.shift c.actual.bits h) (x : Bool) :
    ∃ s t, (Burst.Data.side c.p)[c.src]?=some s ∧ (Burst.Data.side c.p)[c.dst]?=some t ∧
      Takes h x s t c.actual.n c.bonus := by
  let sheet : Sheet := ⟨c.actual.n,c.actual.shift,c.actual.bits,0,0⟩
  obtain ⟨u,b,f⟩ := Sheet.matching (i:=c.actual) (s:=sheet) (a:=h) rfl rfl rfl a
  obtain ⟨s,t,l,m,v⟩ := cross g f x
  simp only [Burst.Shape.fits,decide_eq_true_eq,Bool.and_eq_true] at f
  exact ⟨s,t,l,m,u,b,f.1.1,v⟩

end Flex

end Detour.Library
end HP3D.Profile.Runs.Strip
