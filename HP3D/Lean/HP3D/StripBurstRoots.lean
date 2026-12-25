module

public import HP3D.StripBurstStarts

/-! Every declared restart entry must dominate a genuine output from a strictly positive bank index. -/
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

def coincides (i j : Node) := i.head.same j.head && allows i.value j.value

def restart (bank : Bank) (n c r : ℕ) :=
  let b := r/1024
  if 0<b ∧ b<n then
    match (bank b)[r%1024]? with
    | none => false
    | some u => coincides (summary c) (summary u)
  else false

def matchesAll (bank : Bank) (n : ℕ) : List ℕ → List ℕ → Bool
  | [],[] => true
  | c::cs,r::rs => restart bank n c r && matchesAll bank n cs rs
  | _,_ => false

variable {t : Bool → List Shape} {bank : Bank} {n c r : ℕ} {A : Offers}
    {l roots : List ℕ}

theorem match_one (s : Span t bank 1 n) (p : ∀ u ∈ bank 0, Ready t A (summary u))
    (m : c ∈ bank 0) (h : restart bank n c r) : Genuine t A (summary c) := by
  simp only [restart] at h
  split at h
  · rename_i e
    split at h
    · contradiction
    rename_i u g
    have a := (p c m).1
    obtain ⟨b,d⟩ := strict s p e.1 e.2 _ (List.mem_of_getElem? g)
    simp only [coincides,Bool.and_eq_true] at h
    have v : Node.Played t A ⟨(summary c).head,(summary u).value⟩ := by
      rw [Frame.equal h.1]
      exact d
    exact ⟨a,Node.enlarge v (allows_ok a b h.2)⟩
  contradiction

theorem matched (a : matchesAll bank n l roots) (m : c ∈ l) :
    ∃ r, restart bank n c r := by
  induction l generalizing roots with
  | nil => simp at m
  | cons b l ih =>
    cases roots with
    | nil => simp [matchesAll] at a
    | cons r rs =>
      rw [matchesAll,Bool.and_eq_true] at a
      rcases List.mem_cons.mp m with rfl|g
      · exact ⟨r,a.1⟩
      exact ih a.2 g

theorem rooted (s : Span t bank 1 n) (e : initialOK bank)
    (h : matchesAll bank n (bank 0) roots) :
    ∀ c ∈ bank 0, Genuine t (offers t bank) (summary c) := by
  intro c m
  obtain ⟨r,g⟩ := matched h m
  exact match_one s (admissible t e) m g

end Run

end Burst.Lane

end Detour.Library
end HP3D.Profile.Runs.Strip
