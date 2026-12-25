module

public import HP3D.StripShared
public import HP3D.StripGoal
public import HP3D.StripBalancePay

/-! Restarting an adaptive finite proof at successive four-flag windows. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Train

structure Schedule (M Z K B : ℕ) (A : Offers) (F c : Flags → ℤ) : Prop where
  bound : K ≤ Z
  size : 11 ≤ M
  charge : LocalCharge F c
  initial : ∀ w : Flags, w.length ≤ 4 → ∃ a, A w a ∧ ∀ i r, a i r → r ≤ B
  finish : ∀ w a, A w a → ∃ p r, a (Bare.index p) r ∧ -(B:ℤ) ≤ r
  root : ∀ w a, w.length=4 → A w a → Covers M Z c A K false w (start a)

theorem Schedule.verified {M Z K B : ℕ} {A : Offers} {F c : Flags → ℤ}
    (h : Schedule M Z K B A F c) : Verified F := by
  obtain ⟨C,v⟩ := finite_bound F (K+3)
  let P : Claims := fun f a z => A (f.take 4) a ∧ z = F f
  refine ⟨M,Z,C+B,B,P,?_,h.size,?_⟩
  · rintro f a z d ⟨g,rfl⟩
    by_cases short : f.length ≤ K+3
    · obtain ⟨p,r,e,t⟩ := h.finish _ _ g
      have := v f short
      have := h.bound
      exact .inl ⟨by omega,p,r,e,by omega⟩
    have l : (f.take 4).length=4 := by simp; omega
    obtain ⟨b,m,s,q,i,j,o,r⟩ := (h.root _ _ l g).run h.charge
      (f:=f.drop 4) l (by simp; omega) (by simpa using h.bound)
      (by simp) (beginCut M Z a)
    simp only [List.take_append_drop,List.nil_append,zero_add] at q r
    exact .inr ⟨m,s,b,F s,q,i,by omega,⟨o,rfl⟩,r⟩
  intro f _
  obtain ⟨a,g,t⟩ := h.initial (f.take 4) (by simp)
  exact ⟨a,F f,⟨g,rfl⟩,t,by omega⟩

theorem verified_pays {F : Flags → ℤ} (h : Verified F) : Pays F := by
  obtain ⟨_,_,_,_,_,p,m,g⟩ := h
  exact p.pays m g

end Train

end Detour.Library
end HP3D.Profile.Runs.Strip
