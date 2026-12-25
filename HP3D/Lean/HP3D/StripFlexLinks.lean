module

public import HP3D.StripFlexBank

/-! Concatenate verified block intervals and induct from the initial entries to all exported records. -/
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

def Span (q : Plan) (bank : Bank) (s e : ℕ) :=
  ∀ j, s ≤ j → j < e → Link q bank j

variable {q : Plan} {bank : Bank} {a b c n : ℕ} {A : Offers}

theorem Span.empty (q : Plan) (bank : Bank) (a : ℕ) :
    Span q bank a a := by intro j l r;omega

theorem Span.single (e : Link q bank a) : Span q bank a (a+1) := by
  intro j l r
  rwa [show j=a by omega]

theorem Span.append (l : Span q bank a b) (r : Span q bank b c) : Span q bank a c := by
  intro j p h
  rcases lt_or_ge j b with d|d
  · exact l j p d
  exact r j d h

theorem known (s : Span q bank 1 n) (p : ∀ u ∈ bank 0, Ready q A (summary u)) :
    Known q A bank n := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro l u e
    by_cases j : i=0
    · exact p u (j ▸ e)
    have h : Known q A bank i := fun k g => ih k g (g.trans l)
    exact (s i (by omega) l A h u e).ready

theorem strict (s : Span q bank 1 n) (p : ∀ u ∈ bank 0, Ready q A (summary u))
    (l : 0<a) (r : a<n) : ∀ u ∈ bank a, Genuine q A (summary u) :=
  s a l r A (fun _ g => known s p _ (g.trans r))

end Packed

end Flex

end Detour.Library
end HP3D.Profile.Runs.Strip
