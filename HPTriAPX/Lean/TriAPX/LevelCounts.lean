module
public import TriAPX.LocalRoles

/-! No interval assumption is needed on the set of clauses of a
level, or on the set of their positions in the global disk order. -/
@[expose] public section
namespace TriAPX
open Finset
variable {v n m t : ℕ}

def fiberAt {n t : ℕ} (level : Fin n → Fin t) (j : Fin t) :=
  univ.filter fun i => level i = j

theorem inFiber {n t : ℕ} {level : Fin n → Fin t} {i : Fin n} {j : Fin t} :
    i ∈ fiberAt level j ↔ level i = j := by simp [fiberAt]

namespace Formula
variable (F : Formula v n) (slot : Fin m ≃ F.DiskId) (level : Fin n → Fin t)

def diskLevel (x : Fin m) := level (F.firstUser (slot x))

theorem diskCount (j : Fin t) :
    (fiberAt (F.diskLevel slot level) j).card ≤ 242*(fiberAt level j).card := by
  let choices := fun i => univ.image fun u => slot.symm (F.demand i u)
  have b (i : Fin n) : (choices i).card ≤ 242 := by
    apply card_image_le.trans
    rw [card_univ,demandCount]
  have h : fiberAt (F.diskLevel slot level) j ⊆ (fiberAt level j).biUnion choices := by
    intro x r
    obtain ⟨u,e⟩ := F.demanded (F.firstUses (slot x))
    refine mem_biUnion.mpr ⟨F.firstUser (slot x),inFiber.mpr ((inFiber (level := F.diskLevel slot level) (i := x)).mp r),?_⟩
    exact mem_image.mpr ⟨u,mem_univ _,(congrArg slot.symm e).trans (slot.symm_apply_apply x)⟩
  rw [Nat.mul_comm]
  exact (card_le_card h).trans
    (card_biUnion_le_card_mul _ _ _ (fun i _ => b i))

theorem includeDisk (ok : F.Independent level) {j : Fin t} {i : Fin n}
    (mem : i ∈ fiberAt level j) {x : Fin m} (h : i ∈ F.users (slot x)) :
    x ∈ fiberAt (F.diskLevel slot level) j :=
  inFiber.mpr ((F.sameLevel ok h).trans (inFiber.mp mem))

end Formula
end TriAPX
