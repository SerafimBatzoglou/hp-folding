module

public import HP3D.StripFlexStarts

/-! Every restart must point to a genuine output with an equal window and sufficient starting credits. -/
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

def restart (bank : Bank) (n c r : ℕ) :=
  let b := r/4096
  if 0<b ∧ b<n then
    match (bank b)[r%4096]? with
    | none => false
    | some u => carries (summary c) (summary u)
  else false

def matchesAll (bank : Bank) (n : ℕ) : List ℕ → List ℕ → Bool
  | [],[] => true
  | c::cs,r::rs => restart bank n c r && matchesAll bank n cs rs
  | _,_ => false

variable {q : Plan} {bank : Bank} {n c r : ℕ} {A : Offers}
    {l roots : List ℕ}

theorem match_one (s : Span q bank 1 n) (p : ∀ u ∈ bank 0, Ready q A (summary u))
    (m : c ∈ bank 0) (h : restart bank n c r) : Genuine q A (summary c) := by
  simp only [restart] at h
  split at h
  · rename_i e
    split at h
    · cases h
    rename_i u g
    have a := (p c m).1
    exact carried a (strict s p e.1 e.2 _ (List.mem_of_getElem? g)) h
  cases h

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

theorem rooted (s : Span q bank 1 n) (e : initialOK bank)
    (h : matchesAll bank n (bank 0) roots) :
    ∀ c ∈ bank 0, Genuine q (offers q bank) (summary c) := by
  intro c m
  obtain ⟨r,g⟩ := matched h m
  exact match_one s (admissible q e) m g

end Packed

end Flex

end Detour.Library
end HP3D.Profile.Runs.Strip
