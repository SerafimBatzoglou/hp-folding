module

public import HP3D.StripBurstExpand
public import HP3D.StripBurstGraph

/-! All finite continuations at once. Individual block proofs need no shared global height bound. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Burst.Lane
open HP3D.Wide

open Train

def forest (A : Offers) : Records :=
  fun k x y z a F => ∃ G, Closed A G ∧ G k x y z a F

variable {A : Offers} {G H : Records} {k n : ℕ} {x y z a : Bool} {F E : Menu}

theorem widen (h : Child A G k x y z a F) (l : k ≤ n)
    (f : ∀ j b c d e t, G j b c d e t → H j b c d e t) : Child A H n x y z a F := by
  rcases h with g|⟨j,m,d⟩
  · exact .inl g
  exact .inr ⟨j,m.trans_le l,f _ _ _ _ _ _ d⟩

theorem closed (A : Offers) : Closed A (forest A) := by
  rintro k x y z a F ⟨G,h,e⟩ b
  obtain ⟨R,f,c⟩ := h _ _ _ _ _ _ e b
  exact ⟨R,f,widen c le_rfl (fun _ _ _ _ _ _ d => ⟨G,h,d⟩)⟩

theorem grow (h : ∀ b, ∃ R, Supplies x y z F R ∧ Child A (forest A) k y z a b R) :
    forest A k x y z a F := by
  let U : Records := fun j i p q r t => ∀ b, ∃ R, Supplies i p q t R ∧
    Child A (forest A) j p q r b R
  refine ⟨U,?_,h⟩
  intro j i p q r t f b
  obtain ⟨R,g,c⟩ := f b
  exact ⟨R,g,widen c le_rfl (closed A)⟩

theorem enrich (h : forest A k x y z a F) (e : ∀ u i r, F u i r → E u i r) :
    forest A k x y z a E := by
  apply grow
  intro b
  obtain ⟨R,g,c⟩ := closed A _ _ _ _ _ _ h b
  refine ⟨R,?_,c⟩
  intro t j s f
  rcases g t j s f with ⟨u,r,l,q,v⟩|⟨l,u,i,r,v,q,m⟩
  · exact .inl ⟨u,r,l,e _ _ _ q,v⟩
  exact .inr ⟨l,u,i,r,v,e _ _ _ q,m⟩

end Burst.Lane

end Detour.Library
end HP3D.Profile.Runs.Strip
