module

public import HP3D.StripFlexOffer

/-! Bring child fees to a common reference before merging. Equal prices require only one packed addition. -/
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

def Raised (v : ℕ) (d : ℤ) (u : ℕ) :=
  ∀ a p j r, owed u a p j r → owed v a p j (r+d+1200)

def bump (d : ℤ) (v : ℕ) := v + fill 20 9800 (d+1200).toNat

def aligned (d e : ℤ) (u v : ℕ) : Option ℕ :=
  if d=e then
    let w := bump d (merge 20 9800 u v)
    if Lane.clean 20 9800 w then some w else none
  else
    let i := bump d u
    let j := bump e v
    if Lane.clean 20 9800 i && Lane.clean 20 9800 j then some (merge 20 9800 i j) else none

variable {d e : ℤ} {u v w : ℕ}

theorem bump_ok (h : Good v) (l : -1200 ≤ d ∧ d ≤ 900) (c : Lane.clean 20 9800 (bump d v)) :
    Good (bump d v) ∧ Raised (bump d v) d v := by
  have s : (d+1200).toNat < bias 20 := by change _ < 1048576;omega
  refine ⟨added h (filled _ s) c,?_⟩
  rintro a p j r ⟨m,t,f⟩
  have k := atSlot p m t
  refine ⟨m,t,?_⟩
  rw [bump,(adding h (filled _ s)).2 _ k,filling k (s.trans (small 20).2.1)]
  unfold Lane.Claims at *
  omega

theorem align (a : Good u) (b : Good v)
    (l : -1200 ≤ d ∧ d ≤ 900) (h : -1200 ≤ e ∧ e ≤ 900) (z : aligned d e u v = some w) :
    Good w ∧ Raised w d u ∧ Raised w e v := by
  unfold aligned at z
  split at z
  · rename_i eq
    subst e
    dsimp only at z
    split at z
    · rename_i c
      cases z
      obtain ⟨g,r⟩ := bump_ok (merged a b) l c
      have p := Packed.maximum a b
      exact ⟨g,fun _ _ _ _ f => r _ _ _ _ (p.1 _ _ _ _ f),
        fun _ _ _ _ f => r _ _ _ _ (p.2 _ _ _ _ f)⟩
    contradiction
  dsimp only at z
  split at z
  · rename_i c
    cases z
    obtain ⟨s,t⟩ := Bool.and_eq_true_iff.mp c
    obtain ⟨g,r⟩ := bump_ok a l s
    obtain ⟨i,j⟩ := bump_ok b h t
    have p := Packed.maximum g i
    exact ⟨merged g i,fun _ _ _ _ f => p.1 _ _ _ _ (r _ _ _ _ f),
      fun _ _ _ _ f => p.2 _ _ _ _ (j _ _ _ _ f)⟩
  contradiction

end Packed

end Flex

end Detour.Library
end HP3D.Profile.Runs.Strip
