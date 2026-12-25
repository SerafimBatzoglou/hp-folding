module

public import HP3D.RefinedRoute

/-! The charge for offer 35 is subadditive because a group start can disappear at a cut. No information about a later flag is required. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour.Library.Refined
open Six

open Affine

def fee (f : Flags) : ℤ :=
  360*(f.length:ℤ) - 408*f.count true - 1256*Affine.hits r5 f

theorem changes (f t : Flags) :
    Affine.hits r5 f + Affine.hits r5 t ≤ Affine.hits r5 (f++t) := by
  induction f with
  | nil => simp [Affine.hits]
  | cons x f ih =>
    simp only [List.cons_append,Affine.hits]
    have a : probe r5 (x::f) → probe r5 (x::(f++t)) := by
      cases f <;> simp [probe,r5]
    split_ifs <;> first | omega | tauto

theorem cut (f t : Flags) : fee (f++t) ≤ fee f + fee t := by
  unfold fee
  rw [List.length_append,List.count_append]
  have := changes f t
  omega

theorem upper (f : Flags) : fee f ≤ 360*(f.length:ℤ) := by unfold fee; omega

def Stop (v : Flags) :=
  ∀ c : Flags, c.length=3 →
    ∃ (σ : Equiv.Perm Class) (d : Class → ℤ), 6*fee v ≤ ∑ i, d i ∧
    ∀ (i : Class) (t : Flags) (z : ℤ),
      Account (σ i) ((c++v).drop v.length ++ t) z →
        Account i (c++v++t) (d i+z)

def Tree := ∀ f : Flags, 96 ≤ f.length → ∃ v t, f=v++t ∧ v≠[] ∧ Stop v

theorem Tree.funded (h : Tree) (c f : Flags) (e : c.length=3) :
    Funded (c++f) (fee f-210000) := by
  by_cases b : 96 ≤ f.length
  · obtain ⟨v,t,rfl,n,k⟩ := h f b
    rw [← List.append_assoc]
    obtain ⟨a,p,r⟩ := h.funded ((c++v).drop v.length) t (by simp [e])
    obtain ⟨σ,d,l,j⟩ := k c e
    refine ⟨fun i => d i+a (σ i),fun i => j i _ _ (p _),?_⟩
    rw [sum_add_distrib,Equiv.sum_comp σ a]
    have := cut v t
    omega
  obtain ⟨d,g,r⟩ := Six.terminal (c++f)
  have := upper f
  rw [List.length_append,e] at r
  exact ⟨d,g,by omega⟩
termination_by f.length
decreasing_by
  have := List.length_pos_iff.mpr n
  simp_all only [List.length_append]
  omega

theorem Tree.any (h : Tree) (f : Flags) : Funded f (fee f-212000) := by
  by_cases b : 3 ≤ f.length
  · have e : (f.take 3).length=3 := by simp [b]
    obtain ⟨d,a,q⟩ := h.funded _ (f.drop 3) e
    rw [List.take_append_drop] at a
    have t := cut (f.take 3) (f.drop 3)
    rw [List.take_append_drop] at t
    have := upper (f.take 3)
    exact ⟨d,a,by omega⟩
  obtain ⟨d,a,q⟩ := Six.terminal f
  have := upper f
  exact ⟨d,a,by omega⟩

theorem price (f : Flags) :
    8*(invoice 35).raw f = 1280*(f.length:ℤ)+480*f.count true+fee f := by
  simp only [Invoice.raw,invoice,Affine.total,Six.ones,fee]
  ring

theorem Tree.paid (h : Tree) : Affine.Paid 35 := by
  refine ⟨12018+4*127,360000,fun f => ?_⟩
  obtain ⟨i,l,p,_,⟨t,a⟩,q⟩ := best (h.any f)
  obtain ⟨v,⟨w,m,r,x,y,b⟩,d⟩ := p.offer
  refine ⟨v,⟨w,m,r,f.take (Six.offset i)++x,y++t,?_⟩,?_⟩
  · conv => lhs; rw [← List.take_append_drop (Six.offset i) f,a,b]
    simp [List.append_assoc]
  have e : Six.offset i ≤ 2 := by unfold Six.offset; omega
  rw [List.length_drop] at q
  rw [Invoice.ask,show (invoice 35).d=60 by rfl]
  have := price f
  omega

end Detour.Library.Refined

end HP3D.Profile.Runs.Strip
