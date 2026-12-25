module

public import HP3D.StripTravel

/-! A strip occupancy mask. Depth twelve represents that site and the whole remaining outward ray, so disjoint bits certify disjoint unbounded sets. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour

def point (i : ℕ) := pt (((i%33:ℕ):ℤ)-16) (-((i/33%13:ℕ):ℤ)) (i/429:ℕ)

def pixel (v : Cell) :=
  (v 0+16).toNat + 33 * min 12 (-v 1).toNat + 429*(v 2).toNat

def screen (v : Cell) := -16 ≤ v 0 ∧ v 0 ≤ 16 ∧ v 1 ≤ 0 ∧ 0 ≤ v 2

def zone (M : ℕ) := {v : Cell | screen v ∧ M.testBit (pixel v)}

theorem visible (i : ℕ) : screen (point i) := by
  simp [point,screen]; omega

theorem index (i : ℕ) : pixel (point i)=i := by
  simp [point,pixel]
  omega

theorem atPoint (M i : ℕ) : point i ∈ zone M ↔ M.testBit i := by
  simp [zone,visible,index]

variable {M N i : ℕ}

theorem clean (e : M &&& N = 0) : Disjoint (zone M) (zone N) := by
  apply Set.disjoint_left.mpr
  rintro v ⟨_,a⟩ ⟨_,b⟩
  have := congrArg (fun m => Nat.testBit m (pixel v)) e
  simp [Nat.testBit_and,a,b] at this

theorem includeL (M N : ℕ) : zone M ⊆ zone (M ||| N) :=
  fun _ e => ⟨e.1,by rw [Nat.testBit_or,e.2]; simp⟩

theorem joined (M N : ℕ) : zone (M ||| N) = zone M ∪ zone N := by
  ext v
  simp only [zone,Set.mem_ofPred_eq,Set.mem_union,Nat.testBit_or,Bool.or_eq_true]
  tauto

def erase (M i : ℕ) := M ^^^ (1 <<< i)

theorem erased (h : M.testBit i = true) : point i ∉ zone (erase M i) ∧
    zone (erase M i) ⊆ zone M := by
  constructor
  · simp [atPoint,erase,Nat.testBit_xor,Nat.testBit_shiftLeft,h]
  intro v a
  refine ⟨a.1,?_⟩
  have y := a.2
  rw [erase,Nat.testBit_xor,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow] at y
  by_cases g : pixel v=i
  · rwa [g]
  simpa [g,Ne.symm g] using y

end Detour

end HP3D.Profile.Runs.Strip
