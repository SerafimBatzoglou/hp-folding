module

public import HP3D.StripBurstBank

/-! Join consecutive bank portions and derive all genuine outputs from the initial restart assumptions. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Burst.Lane
open HP3D.Wide

open Train

namespace Run

def Span (t : Bool → List Shape) (bank : Bank) (s e : ℕ) :=
  ∀ j, s ≤ j → j < e → Link t bank j

variable {t : Bool → List Shape} {bank : Bank} {a b c n : ℕ} {A : Offers}

theorem Span.empty (t : Bool → List Shape) (bank : Bank) (a : ℕ) :
    Span t bank a a := by intro j l r;omega

theorem Span.single (e : Link t bank a) : Span t bank a (a+1) := by
  intro j l r
  rwa [show j=a by omega]

theorem Span.append (l : Span t bank a b) (r : Span t bank b c) : Span t bank a c := by
  intro j p q
  rcases lt_or_ge j b with d|d
  · exact l j p d
  exact r j d q

theorem known (s : Span t bank 1 n) (p : ∀ u ∈ bank 0, Ready t A (summary u)) :
    Known t A bank n := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro l u e
    by_cases j : i=0
    · exact p u (j ▸ e)
    have h : Known t A bank i := fun k g => ih k g (g.trans l)
    exact (s i (by omega) l A h u e).ready

theorem strict (s : Span t bank 1 n) (p : ∀ u ∈ bank 0, Ready t A (summary u))
    (l : 0<a) (r : a<n) : ∀ u ∈ bank a, Genuine t A (summary u) :=
  s a l r A (fun _ g => known s p _ (g.trans r))

end Run

end Burst.Lane

end Detour.Library
end HP3D.Profile.Runs.Strip
