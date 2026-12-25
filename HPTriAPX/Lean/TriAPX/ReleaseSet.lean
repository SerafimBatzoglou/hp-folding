module
public import TriAPX.RaiseCells

/-! The omitted disk identifiers form the image of the failed
clauses under the first-literal map. This map is injective. -/
@[expose] public section
namespace TriAPX.Patch.Single
open Formula Dimensions Finset
variable (A : Single) (a : Assignment A.v)

def testDisk (u : Request A.n) := A.book.idOf (.inr u)
def released := (failures A.F a).image fun i => A.testDisk (lead i)

theorem roleOf (x : A.F.DiskId) : A.role (A.book.idOf x) = x :=
  A.book.slot.apply_symm_apply x

theorem testRole (u : Request A.n) : A.role (A.testDisk u) = .inr u := A.roleOf _

theorem supplyRole (i : Fin A.P.N) : A.role (A.gate i) = .inl (A.F.numbering.symm i) :=
  A.roleOf _

theorem testUnique : Function.Injective A.testDisk := by
  intro x y h
  exact Sum.inr.inj (((A.testRole x).symm.trans (congrArg A.role h)).trans (A.testRole y))

theorem keptGate (i : Fin A.P.N) : A.gate i ∉ A.released a := by
  intro h
  obtain ⟨j,_,e⟩ := mem_image.mp h
  have g := congrArg A.role e
  rw [A.testRole,A.supplyRole] at g
  contradiction

theorem releaseTest (u : Request A.n) : A.testDisk u ∈ A.released a ↔ A.F.skip a u = true := by
  rw [A.F.skip_iff]
  constructor
  · intro h
    obtain ⟨i,s,e⟩ := mem_image.mp h
    rw [←A.testUnique e]
    exact ⟨rfl,s⟩
  rintro ⟨e,s⟩
  exact mem_image.mpr ⟨u.1,s,congrArg A.testDisk e.symm⟩

theorem releaseCount : (A.released a).card = (failures A.F a).card := by
  apply card_image_of_injective
  intro i j h
  exact congrArg Prod.fst (A.testUnique h)

theorem retained (u : Request A.n) :
    A.testDisk u ∉ A.released a ↔ A.cellAt a u ∈ A.raised a := by
  rw [A.releaseTest,A.high_iff]
  cases A.F.skip a u <;> decide

end TriAPX.Patch.Single
