module
public import TriAPX.CellMargins

/-! Choose the set of raised cells simultaneously across all rows.
A full test clears the nominal bottom of every gate. -/
@[expose] public section
namespace TriAPX.Patch.Single
open Formula Dimensions Finset
variable (A : Single) (a : Assignment A.v)

def bits (i : Fin A.P.N) := A.F.columnBit a (A.F.numbering.symm i)
def address (u : Request A.n) := A.book.pos (A.F.owner u)
def cellAt (u : Request A.n) := cellIndex (A.address u) (A.F.offsetAt u) - 100*A.F.phase a u
def bottom (i : Fin A.P.N) := cellIndex i (edge (A.bits a i))
def raised := (univ.filter fun u : Request A.n => A.F.skip a u = false).image (A.cellAt a)

theorem bitAt (u : Request A.n) :
    A.bits a (A.address u) = A.F.columnBit a (A.F.owner u) := by
  have e : A.address u = A.F.numbering (A.F.owner u) := Fin.ext (Nat.zero_add _)
  unfold bits
  exact congrArg (A.F.columnBit a)
    ((congrArg A.F.numbering.symm e).trans (A.F.numbering.symm_apply_apply _))

theorem valid (u : Request A.n) : 1 ≤ A.cellAt a u ∧ A.cellAt a u ≤ A.P.cells :=
  testRange _ (A.F.offsetBound u) (A.F.phaseBound a u)

theorem relative (u : Request A.n) :
    A.cellAt a u = cellIndex (A.address u) (A.F.delta a u) := by
  unfold cellAt cellIndex Formula.delta
  ring

theorem fullClear (u : Request A.n) (h : A.F.skip a u = false) (i : Fin A.P.N) :
    A.cellAt a u+1 ≤ A.bottom a i ∨ A.bottom a i+101 ≤ A.cellAt a u := by
  rw [A.relative,bottom]
  by_cases e : i = A.address u
  · rw [e,A.bitAt]
    have v := A.F.full a h
    unfold outside at v
    unfold cellIndex
    omega
  have t := A.F.deltaBound a u
  have r : -100 ≤ edge (A.bits a i) ∧ edge (A.bits a i) ≤ 0 := by
    unfold edge; split <;> omega
  unfold cellIndex
  omega

theorem releaseInside (u : Request A.n) (h : A.F.skip a u = true) :
    A.bottom a (A.address u)+25 ≤ A.cellAt a u ∧ A.cellAt a u ≤ A.bottom a (A.address u)+75 := by
  rw [A.relative,bottom,A.bitAt]
  have v := A.F.omitted a h
  unfold interior at v
  unfold cellIndex
  omega

theorem highClear {j : ℤ} (h : j ∈ A.raised a) (i : Fin A.P.N) :
    j+1 ≤ A.bottom a i ∨ A.bottom a i+101 ≤ j := by
  obtain ⟨u,w,e⟩ := mem_image.mp h
  rw [←e]
  exact A.fullClear a u (mem_filter.mp w).2 i

theorem high_iff (u : Request A.n) : A.cellAt a u ∈ A.raised a ↔ A.F.skip a u = false := by
  refine ⟨fun h => ?_,fun t => mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,t⟩,rfl⟩⟩
  cases e : A.F.skip a u
  · rfl
  have := A.highClear a h (A.address u)
  have := A.releaseInside a u e
  omega

end TriAPX.Patch.Single
