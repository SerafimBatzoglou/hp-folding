module

public import HP3D.StripFlexStream
public import HP3D.StripBurstEntrance

/-! A finite height bound works at every larger depth. Only the input records may stop without consuming a flag. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Flex
open Train Burst

namespace Packed
open Burst.Lane HP3D.Wide

def needs (q : Plan) (i : Lane.Node) :=
  physical q i.head.x (requests Data.side i)

def Ready (q : Plan) (A : Offers) (i : Lane.Node) :=
  Good i.value ∧ ∃ k : ℕ, ∀ n Z : ℕ, k ≤ n → 27 ≤ Z →
    Train.Covers 1024 Z q.cost A n true i.head.window (needs q i)

def Genuine (q : Plan) (A : Offers) (i : Lane.Node) :=
  Good i.value ∧ ∃ k : ℕ, ∀ n Z : ℕ, k ≤ n → 27 ≤ Z →
    ∀ past R, (∀ u j r, needs q i u j r → R u j r) →
      Train.Covers 1024 Z q.cost A n past i.head.window R

variable {q : Plan} {A : Offers} {i j k : Lane.Node}

theorem Genuine.ready (h : Genuine q A i) : Ready q A i := by
  obtain ⟨g,n,e⟩ := h
  exact ⟨g,n,fun m z l a => e m z l a true _ (fun _ _ _ d => d)⟩

theorem made (a : Ready q A i) (b : Ready q A j) (g : Good k.value)
    (p : Edge q Data.side k false i) (s : Edge q Data.side k true j) :
    Genuine q A k := by
  obtain ⟨_,l,v⟩ := a
  obtain ⟨_,m,w⟩ := b
  obtain ⟨x₁,y₁,z₁,a₁,e₁⟩ := p
  obtain ⟨x₂,y₂,z₂,a₂,e₂⟩ := s
  refine ⟨g,max l m + 1,?_⟩
  rintro (_|n) Z h f past R r
  · omega
  refine .fork (fun d => if d then needs q j else needs q i) ?_ ?_
  · intro d
    cases d
    · simp only [needs,x₁,Bool.false_eq_true,↓reduceIte]
      exact Flex.step (a:=k.head.a) (b:=false) f e₁ r
    simp only [needs,x₂,↓reduceIte]
    exact Flex.step (a:=k.head.a) (b:=true) f e₂ r
  intro d
  cases d
  · have e := v n Z (by omega) f
    rw [Lane.Frame.window,x₁,y₁,z₁,a₁] at e
    exact e
  have e := w n Z (by omega) f
  rw [Lane.Frame.window,x₂,y₂,z₂,a₂] at e
  exact e

end Packed

end Flex

end Detour.Library
end HP3D.Profile.Runs.Strip
