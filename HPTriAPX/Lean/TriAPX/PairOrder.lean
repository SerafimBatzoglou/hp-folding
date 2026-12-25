module
public import TriAPX.UnitBudget

/-! The physical strip number and side are equivalent to a visit time.
Both sides inherit the same label and the same placement. -/
@[expose] public section
namespace TriAPX.Slots
variable {k : ℕ} {T : ℤ}

abbrev PairId (k : ℕ) := Fin (4*k) × Bool

def index (a : PairId k) : Fin (8*k) :=
  ⟨if a.2 then (times k a.1).2 else (times k a.1).1,by
    obtain ⟨h,g,_⟩ := both a.1.isLt
    split <;> omega⟩

def owner (i : Fin (8*k)) : PairId k := (⟨strip k i,in_range i.isLt⟩,rear k i)

theorem owner_index (a : PairId k) : owner (index a) = a := by
  obtain ⟨_,_,u,v,x,y⟩ := both a.1.isLt
  apply Prod.ext
  · apply Fin.ext
    change strip k (if a.2 then _ else _) = a.1.val
    split <;> assumption
  change rear k (if a.2 then _ else _) = a.2
  split
  · exact y.trans (by assumption : a.2 = true).symm
  rename_i h
  exact x.trans (by cases e : a.2 <;> simp_all)

theorem index_owner (i : Fin (8*k)) : index (owner i) = i :=
  Fin.ext (lookup i.isLt)

theorem index_inj : Function.Injective (index (k := k)) :=
  Function.LeftInverse.injective owner_index

namespace Rack
variable (D : Rack k T)

def markSize (a : Fin (4*k)) := (D.mount a a.isLt).j.toNat
def place (a : Fin (4*k)) := (D.mount a a.isLt).shift

theorem positive (a : Fin (4*k)) : 0 < D.markSize a :=
  by have := (D.mount a a.isLt).label; unfold markSize; omega

theorem index_data (a : PairId k) :
    (D.unit (index a) (index a).isLt).j = D.markSize a.1 ∧
    (D.unit (index a) (index a).isLt).shift = D.place a.1 ∧
    rear k (index a) = a.2 ∧ strip k (index a) = a.1.val := by
  have g : ∀ i : Fin (8*k),
      (D.unit i i.isLt).j = D.markSize (owner i).1 ∧
      (D.unit i i.isLt).shift = D.place (owner i).1 ∧
      rear k i = (owner i).2 ∧ strip k i = (owner i).1.val := by
    intro i
    refine ⟨?_,rfl,rfl,rfl⟩
    exact (Int.toNat_of_nonneg (D.unit i i.isLt).label.le).symm
  have t := g (index a)
  rwa [owner_index] at t

end Rack
end TriAPX.Slots
