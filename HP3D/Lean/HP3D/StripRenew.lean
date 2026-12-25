module

public import HP3D.StripRelay

/-! Induction on the number of remaining flags. A local certificate may choose a fresh state and a cut after inspecting the input. Only the initial credit and the terminal error need absolute bounds. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour.Library
namespace Train

abbrev Claims := Flags → Credit → ℤ → Prop

def Progress (M C : ℕ) (P : Claims) :=
  ∀ f a z, P f a z → Plan M a f (z-C) ∨
    ∃ u t b v, f=u++t ∧ u≠[] ∧ P t b v ∧ Relay M a b u (z-v)

def Pays (F : Flags → ℤ) :=
  ∃ D K : ℕ, ∀ f, ∃ v, Offered D f v ∧ F f ≤ 100*(v:ℤ)+K

variable {M C B : ℕ} {P : Claims} {F G : Flags → ℤ}

theorem Progress.induct (p : Progress M C P) (f : Flags) (a : Credit) (z : ℤ)
    (e : P f a z) : Plan M a f (z-C) := by
  rcases p f a z e with h | ⟨u,t,b,v,rfl,n,k,q⟩
  · exact h
  have h := Progress.induct p t b v k
  rw [show z-C = z-v+(v-C) by ring]
  exact q _ _ h
termination_by f.length
decreasing_by
  have := List.length_pos_iff.mpr n
  have q : f = u++t := by assumption
  rw [q,List.length_append]
  omega

theorem Progress.pays (p : Progress M C P)
    (s : ∀ f, ∃ a z, P f a z ∧ (∀ i r, a i r → r ≤ (B:ℤ)) ∧ F f ≤ z+B) :
    Pays F := by
  refine ⟨12018+4*M,400*M+2*B+C,fun f => ?_⟩
  obtain ⟨a,z,e,h,q⟩ := s f
  obtain ⟨v,w,y⟩ := (p.induct f a z e).offer h
  exact ⟨v,w,by omega⟩

theorem Pays.weaken (p : Pays F) (h : ∀ f, G f ≤ F f+B) : Pays G := by
  obtain ⟨D,K,t⟩ := p
  refine ⟨D,K+B,fun f => ?_⟩
  obtain ⟨v,a,b⟩ := t f
  have := h f
  exact ⟨v,a,by omega⟩

theorem Pays.coverage {k : Kind} (p : Pays F)
    (h : ∀ f, target k 1 f ≤ F f+B) : Coverage k :=
  p.weaken h

end Train
end Detour.Library

end HP3D.Profile.Runs.Strip
