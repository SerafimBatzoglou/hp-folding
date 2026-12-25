module

public import HP3D.StripSixCost

/-! Six starts at a rolling frontier. An arbitrary paid substring suffices, so all six initial classes are available without a startup calculation. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour.Library.Six

open Train

abbrev Class := Fin 6

def phase (i : Class) : Bool := decide (3 ≤ i.val)
def offset (i : Class) := i.val%3
def inlet (b : Bool) : ℕ := if b then 2 else 0

def Earn (x : ℕ) (f : Flags) (z : ℤ) :=
  ∃ l : List Call, Good 127 l ∧ (∀ c ∈ l.head?, c.panel.x=x) ∧
    (∃ t, f=word l ++ t) ∧ z + 1760*(f.length:ℤ) ≤ 480*(Train.total l:ℤ)

def Account (i : Class) (f : Flags) := Earn (inlet (phase i)) (f.drop (offset i))

def Funded (f : Flags) (z : ℤ) :=
  ∃ d : Class → ℤ, (∀ i, Account i f (d i)) ∧ 6*z ≤ ∑ i, d i

def Stop (v : Flags) :=
  ∀ c : Flags, c.length=3 →
    ∃ (σ : Equiv.Perm Class) (d : Class → ℤ), 6*(due v:ℤ) ≤ ∑ i, d i ∧
    ∀ (i : Class) (t : Flags) (z : ℤ),
      Account (σ i) ((c++v).drop v.length ++ t) z →
        Account i (c++v++t) (d i+z)

theorem Stop.chain {v c t : Flags} (h : Stop v) (e : c.length=3)
    {z : ℤ} (p : Funded ((c++v).drop v.length ++ t) z) {y : ℤ}
    (g : y ≤ (due v:ℤ)+z) : Funded (c++v++t) y := by
  obtain ⟨a,b,r⟩ := p
  obtain ⟨σ,d,k,f⟩ := h c e
  refine ⟨fun i => d i+a (σ i),fun i => f i _ _ (b _),?_⟩
  rw [sum_add_distrib,Equiv.sum_comp σ a]
  omega

theorem terminal (f : Flags) : Funded f (-1760*(f.length:ℤ)) := by
  refine ⟨fun _ => -1760*(f.length:ℤ),fun i => ?_,by simp [Class]⟩
  refine ⟨[],⟨by simp,by simp⟩,by simp,⟨_,(List.nil_append _).symm⟩,?_⟩
  rw [List.length_drop]
  change -1760*(f.length:ℤ) + 1760*↑(f.length-offset i) ≤ (0:ℤ)
  omega

def Tree := ∀ f : Flags, 40 ≤ f.length →
  ∃ v t, f=v++t ∧ v≠[] ∧ Stop v

theorem Tree.funded (h : Tree) (c f : Flags) (e : c.length=3) :
    Funded (c++f) ((due f:ℤ)-90000) := by
  by_cases b : 40 ≤ f.length
  · obtain ⟨v,t,rfl,n,k⟩ := h f b
    rw [← List.append_assoc]
    have q := h.funded ((c++v).drop v.length) t (by simp [e])
    apply k.chain e q
    have := cut v t
    omega
  obtain ⟨d,g,r⟩ := terminal (c++f)
  have := bound f
  rw [List.length_append,e] at r
  exact ⟨d,g,by omega⟩
termination_by f.length
decreasing_by
  have := List.length_pos_iff.mpr n
  simp_all only [List.length_append]
  omega

theorem Tree.any (h : Tree) (f : Flags) : Funded f ((due f:ℤ)-91000) := by
  by_cases b : 3 ≤ f.length
  · have e : (f.take 3).length=3 := by simp [b]
    obtain ⟨d,a,q⟩ := h.funded _ (f.drop 3) e
    rw [List.take_append_drop] at a
    have t := cut (f.take 3) (f.drop 3)
    rw [List.take_append_drop] at t
    have := bound (f.take 3)
    exact ⟨d,a,by omega⟩
  obtain ⟨d,a,q⟩ := terminal f
  have := bound f
  exact ⟨d,a,by omega⟩

theorem best {f : Flags} {z : ℤ} (p : Funded f z) : ∃ i, Account i f z := by
  obtain ⟨d,a,b⟩ := p
  obtain ⟨i,_,h⟩ := exists_max_image univ d univ_nonempty
  have q := b.trans (sum_le_sum h)
  simp [Class] at q
  obtain ⟨l,k,r,t,u⟩ := a i
  exact ⟨i,l,k,r,t,by omega⟩

theorem Tree.enough (h : Tree) : Enough := by
  refine ⟨12018+4*127,230000,fun f => ?_⟩
  obtain ⟨i,l,p,_,⟨t,a⟩,q⟩ := best (h.any f)
  obtain ⟨v,⟨w,m,r,x,y,b⟩,d⟩ := p.offer
  refine ⟨v,⟨w,m,r,f.take (offset i)++x,y++t,?_⟩,?_⟩
  · conv => lhs; rw [← List.take_append_drop (offset i) f,a,b]
    simp [List.append_assoc]
  have e : offset i ≤ 2 := by unfold offset; omega
  rw [List.length_drop] at q
  omega

theorem Tree.both (h : Tree) : Affine.Paid 36 ∧ Affine.Paid 37 := h.enough.both

end Detour.Library.Six

end HP3D.Profile.Runs.Strip
