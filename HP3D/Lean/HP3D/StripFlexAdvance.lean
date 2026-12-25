module

public import HP3D.StripFlexAlign

/-! The first age block is funded by the chosen moves. Every other age block shifts down one position. -/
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

def joinedFee (b : Lane.Bid) (v : ℕ) := merge 20 9800 b.seed (Lane.skip 20 350 v)

variable {v w u : ℕ} {d : ℤ} {b : Lane.Bid} {t : Bool → List Burst.Shape}
  {h k : Tape} {x : Bool}

theorem deferred (g : Good v) (a : Good b.seed) (o : Raised v d u) :
    Waits d (owed (joinedFee b v)) (owed u) := by
  intro n p j r c
  obtain ⟨l,m,e⟩ := o _ _ _ _ c
  refine ⟨r+d,(Packed.maximum a (Lane.shifted g 350)).2 _ _ _ _ ⟨by omega,m,?_⟩,le_rfl⟩
  rw [Lane.skipped,← Lane.next]
  unfold Lane.Claims at *
  omega

theorem advance (z : Backed t h x b) (a : Good b.seed) (g : Good v)
    (o : Raised v d u) (c : b.meets v) (e : h.follows x k) :
    Advances x d (menu t h (joinedFee b v)) (menu t k u) := by
  rintro f i r ⟨⟨l,L⟩,p,j,q,T,rfl,F⟩
  cases f using List.reverseRecOn with
  | nil =>
    have m := met z g c (o _ _ _ _ F) T
    obtain ⟨s,y,z',R,D,V,w,B,C,N⟩ := increased m (Packed.maximum a (Lane.shifted g 350)).1
    exact .inr ⟨rfl,s,y,z',R,D,V,w,B,C,by omega⟩
  | append_singleton f y =>
    obtain ⟨i,H⟩ := Tape.suffix e
    rw [L,← List.append_assoc,← List.append_assoc] at H
    have f' := congrArg List.reverse H
    simp only [List.reverse_append,List.reverse_singleton,List.singleton_append,
      List.cons.injEq] at f'
    have p' : h.flags=i++l++f := by rw [f'.1] at H;exact List.append_cancel_right H
    obtain ⟨r',C,N⟩ := deferred g a o f.length p j r (by simpa using F)
    exact .inl ⟨f,r',by rw [f'.1],⟨⟨i++l,p'⟩,p,j,q,T,rfl,C⟩,N⟩

end Packed

end Flex

end Detour.Library
end HP3D.Profile.Runs.Strip
