module

public import HP3D.StripFlexRoots
public import HP3D.StripEight

/-! Global certification of a strip price from the numerical checks and linked intervals. -/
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

variable {q : Plan} {A : Offers} {l roots : List ℕ} {bank : Bank} {n : ℕ}

def StartsAt (q : Plan) (A : Offers) (i : Lane.Node) (k : ℕ) :=
  ∀ m Z : ℕ, k≤m → 27≤Z →
    Train.Covers 1024 Z q.cost A m false i.head.window (Train.start (entry q i))

theorem atRoot {i : Lane.Node} (g : Genuine q A i) (a : acceptable i) :
    ∃ k, StartsAt q A i k := by
  obtain ⟨_,k,t⟩ := g
  refine ⟨k,?_⟩
  intro m Z l z
  apply t m Z l z
  intro w j r e
  have d : w=[] := by
    obtain ⟨_,_,⟨⟨_,h⟩,_⟩,_⟩ := e
    rw [blank a] at h
    exact (List.append_eq_nil_iff.mp h.symm).2
  subst w
  exact ⟨rfl,e⟩

theorem shared (p : ∀ c ∈ l, ∃ k, StartsAt q A (summary c) k) :
    ∃ k, ∀ c ∈ l, StartsAt q A (summary c) k := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons c l ih =>
    obtain ⟨d,t⟩ := p c (by simp)
    obtain ⟨m,w⟩ := ih (fun i e => p _ (List.mem_cons_of_mem _ e))
    refine ⟨max d m,?_⟩
    intro i e n Z f g
    rcases List.mem_cons.mp e with rfl|h
    · exact t n Z (by omega) g
    exact w i h n Z (by omega) g

theorem certified (e : initialOK bank) (p : complete bank)
    (h : matchesAll bank n (bank 0) roots) (s : Span q bank 1 n) :
    Train.Certified q.cost := by
  obtain ⟨k,t⟩ := shared (fun c g => atRoot (rooted s e h c g) (first e g))
  refine ⟨1024,max 27 k,k,1048576,offers q bank,le_max_right ..,by decide,
    open_all q e p,last_bare q e,?_⟩
  rintro w a l (⟨f,_⟩|⟨c,g,rfl,rfl⟩)
  · omega
  exact t c g k _ le_rfl (le_max_left ..)

end Packed

end Flex

end Detour.Library
end HP3D.Profile.Runs.Strip
