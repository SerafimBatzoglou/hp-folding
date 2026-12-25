module

public import HP3D.StripBook

/-! A pair of adjacent positions supporting all positive path lengths. One can peel a single site at a time, or two at one bend if a shortcut is present. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour

def Travel (s : Set Cell) (a b : Cell) (k : ℕ) :=
  ∀ n : ℕ, 0 < n → Wire s a b n k

variable {s t : Set Cell} {a b x y : Cell} {k l : ℕ}

theorem Travel.mono (p : Travel s a b k) (u : s ⊆ t) (e : k ≤ l) :
    Travel t a b l := fun _ h => (p _ h).mono u e

theorem Travel.flip (p : Travel s a b k) : Travel s b a k :=
  fun _ h => Returns.Face.flip (p _ h)

theorem Travel.move (p : Travel s a b k) (i : Step x a) (j : Step x b)
    (d : x ∉ s) (c : x ∈ t) (e : s ⊆ t) : Travel t x b (k+2) := by
  intro n u
  match n with
  | 0 => omega
  | 1 =>
    obtain ⟨v,g,_⟩ := p 1 (by decide)
    have m : b ∈ s := g.finish ▸ g.inside _ le_rfl
    exact (Wire.edge j (step_ne j)).mono (Set.insert_subset c
      (Set.singleton_subset_iff.mpr (e m))) (by omega)
  | n+2 =>
    have r := Returns.Face.tack (p (n+1) (by omega)) i d
    rw [show 1+(n+1)=n+2 by omega] at r
    exact r.mono (Set.insert_subset c e) (by omega)

theorem Travel.corner (p : Travel s a b k) (i : Step x y) (j : Step y a)
    (g : Step x a) (h : Step x b) (d : x ∉ s) (f : y ∉ s)
    (c : x ∈ t) (o : y ∈ t) (e : s ⊆ t) : Travel t x b (k+2) := by
  intro n u
  match n with
  | 0 => omega
  | 1 => exact p.move g h d c e 1 (by decide)
  | 2 => exact p.move g h d c e 2 (by decide)
  | n+3 =>
    have z := Returns.Face.tack (p (n+1) (by omega)) j f
    have r := Returns.Face.tack z i (by simp [step_ne i,d])
    rw [show 1+(1+(n+1))=n+3 by omega] at r
    exact r.mono (Set.insert_subset c (Set.insert_subset o e)) (by omega)

end Detour

end HP3D.Profile.Runs.Strip
