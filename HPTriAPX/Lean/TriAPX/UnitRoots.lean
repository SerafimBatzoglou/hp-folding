module
public import TriAPX.DiskLabels

/-! Identify all unit roots with the image of the eight physical visits.
Equal tags within an occurrence only occur at the two prescribed sides. -/
@[expose] public section
namespace TriAPX.Slots
namespace Eight

theorem covers : ∀ rev, ∀ a : PairId 1, ∃ j,
    a = owner (visit rev j false) ∨ a = owner (visit rev j true) := by
  decide +kernel

theorem other : ∀ rev j, (owner (visit rev j false)).2 ≠ (owner (visit rev j true)).2 := by
  decide +kernel

theorem choices (rev : Bool) (j : Fin 4) (a : PairId 1)
    (eq : a.1 = (owner (visit rev j false)).1) :
    a = owner (visit rev j false) ∨ a = owner (visit rev j true) := by
  by_cases e : a.2 = (owner (visit rev j false)).2
  · exact .inl (Prod.ext eq e)
  right
  refine Prod.ext (eq.trans (twin rev j).1) ?_
  have n := other rev j
  cases h : a.2 <;> cases q : (owner (visit rev j false)).2 <;>
    cases r : (owner (visit rev j true)).2 <;> simp_all

end Eight
namespace Outer
open Eight
variable {T : ℤ} {α : Type} [Fintype α] {B : Triples α}
  (A : Outer 1 T) (I : A.slideText.Insert B)

theorem root_iff {x : Idx B.word} :
    x ∈ (A.item I).rootsOf ↔ ∃ a : PairId 1, x = I.mark a := by
  rw [LocalUnit.mem_rootsOf]
  constructor
  · rintro ⟨j,h|h⟩
    · exact ⟨owner (visit I.rev j false),h⟩
    exact ⟨owner (visit I.rev j true),h⟩
  rintro ⟨a,rfl⟩
  obtain ⟨j,h|h⟩ := covers I.rev a
  · exact ⟨j,.inl (congrArg I.mark h)⟩
  exact ⟨j,.inr (congrArg I.mark h)⟩

theorem own_pair (distinct : Function.Injective A.rack.markSize)
    (j : Fin 4) (a : PairId 1)
    (eq : (block B.word ((A.item I).pair j).u).card = (block B.word (I.mark a)).card) :
    I.mark a = ((A.item I).pair j).u ∨ I.mark a = ((A.item I).pair j).v := by
  change (block B.word (I.mark (owner (visit I.rev j false)))).card = _ at eq
  rw [I.size,I.size] at eq
  change 2*A.rack.markSize (owner (visit I.rev j false)).1+1 = 2*A.rack.markSize a.1+1 at eq
  exact (choices I.rev j a (distinct (by omega))).imp (congrArg I.mark) (congrArg I.mark)

end Outer
end TriAPX.Slots
