module
public import TriAPX.BoundaryTime

/-! A local unit has eight ordered markers. Even in a reflected
insertion their order statistics recover the specified pair endpoints. -/
@[expose] public section
namespace TriAPX.Program
open Finset Slots Eight

def turnVisit (rev : Bool) (i : Fin (8*1)) := if rev then i.rev else i

theorem visitRank : ∀ rev i, rank rev (turnVisit rev i) = i.val := by decide +kernel
theorem visitTurn : ∀ rev i, turnVisit rev (turnVisit rev i) = i := by decide +kernel
theorem turnRank : ∀ rev i, (turnVisit rev i).val = rank rev i := by decide +kernel

namespace Visits
variable {α : Type} [Fintype α] {B : Triples α} {T : ℤ}
    {A : Outer 1 T} (I : A.slideText.Insert B)

def site (i : Fin (8*1)) := I.mark (owner (turnVisit I.rev i))

theorem sorted : StrictMono (site I) := by
  intro i j e
  apply A.rank_order I
  rw [visitRank,visitRank]
  exact e

def present (j : Idx B.word) := ∃ a, I.mark a = j

theorem covers (j : Idx B.word) : present I j ↔ ∃ i, site I i = j := by
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨turnVisit I.rev (index a),by rw [site,visitTurn,owner_index]⟩
  rintro ⟨i,rfl⟩
  exact ⟨_,rfl⟩

instance (j : Idx B.word) : Decidable (present I j) := by unfold present; infer_instance

def prior (j : Idx B.word) := univ.filter fun a => present I a ∧ a.val < j.val

theorem number (i : Fin (8*1)) : (prior I (site I i)).card = i.val := by
  rw [← Fin.card_Iio,eq_comm]
  apply card_bij (fun a _ => site I a)
  · intro a h
    exact mem_filter.mpr ⟨mem_univ _,(covers I _).mpr ⟨a,rfl⟩,(sorted I) (mem_Iio.mp h)⟩
  · exact fun _ _ _ _ h => (sorted I).injective h
  intro j h
  obtain ⟨a,b⟩ := (mem_filter.mp h).2
  obtain ⟨l,rfl⟩ := (covers I _).mp a
  exact ⟨l,mem_Iio.mpr ((sorted I).lt_iff_lt.mp b),rfl⟩

theorem locate (j : Idx B.word) (i : Fin (8*1)) :
    present I j ∧ (prior I j).card = rank I.rev i ↔ j = I.mark (owner i) := by
  have r : I.mark (owner i) = site I (turnVisit I.rev i) := by rw [site,visitTurn]
  rw [r,← turnRank,covers]
  constructor
  · rintro ⟨⟨l,rfl⟩,h⟩
    rw [number] at h
    exact congrArg (site I) (Fin.ext h)
  rintro rfl
  exact ⟨⟨_,rfl⟩,number _ _⟩

end Visits
end TriAPX.Program
