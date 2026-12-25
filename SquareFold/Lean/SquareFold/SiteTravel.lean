module

public import SquareFold.SiteRouting

/-! A distance measured forward from the owner of an isolated site.
It clears the owner's entire unit and stops before every subsequent
head of that arm, including the owner on the next lap. -/
@[expose] public section
namespace SquareFold.Sites
open SquareFold.Units

def travel (n a z : ℤ) := if a < z then z-a else z-a+n

variable {s t : Finset ℤ} {n a z r D : ℤ} {P : ℤ → Prop}

namespace Owned

theorem carrier_mem (o : Owned s t a z) : z ∈ carrier s t :=
  carrier_iff.mpr (Or.inr o.mem)

theorem apart (o : Owned s t a z) (f : Frame s t n P) (h : r ∈ s) :
    (z-r)%2=1 ∧ z-r ≤ n-5 ∧ r-z ≤ n-5 ∧ (z+3 ≤ r ∨ r+3 ≤ z) := by
  have c : r ∈ carrier s t := carrier_iff.mpr (Or.inl h)
  have e := f.opposite h o.mem
  unfold gap at e
  obtain ⟨i,j⟩ := o.free _ h
  exact ⟨by omega,f.spread _ o.carrier_mem _ c,f.spread _ c _ o.carrier_mem,by omega⟩

theorem positions (o : Owned s t a z) (f : Frame s t n P)
    (h : a ∈ heads s) (j : r ∈ heads s) :
    (a < z ∧ (r ≤ a ∨ z < r)) ∨ (z < a ∧ z < r ∧ r ≤ a) := by
  have := (o.apart f (head_mem h)).2.2.2
  have := (o.apart f (head_mem j)).2.2.2
  have e := o.owner
  unfold predecessor at e
  split at e
  · rename_i ne
    have := (Finset.mem_filter.mp (Finset.max'_mem _ ne)).2
    by_cases l : r < z
    · have := Finset.le_max' ((heads s).filter (· < z)) r (Finset.mem_filter.mpr ⟨j,l⟩)
      omega
    omega
  rename_i empty
  have no : ¬ r < z := fun lt => empty ⟨r,Finset.mem_filter.mpr ⟨j,lt⟩⟩
  have na : ¬ a < z := fun lt => empty ⟨a,Finset.mem_filter.mpr ⟨h,lt⟩⟩
  have ne : (heads s).Nonempty := ⟨a,h⟩
  rw [dite_eq_left ne] at e
  have := Finset.le_max' _ r j
  omega

theorem distance (o : Owned s t a z) (f : Frame s t n P) (h : a ∈ heads s) :
    3 ≤ travel n a z ∧ travel n a z ≤ n-3 ∧ travel n a z%2=1 := by
  obtain ⟨_,_,_,_⟩ := o.apart f (head_mem h)
  have := f.even
  unfold travel
  split <;> omega

theorem leave (o : Owned s t a z) (f : Frame s t n P) (h : a ∈ heads s) :
    3 ≤ travel n a z - extra s a := by
  have := (o.distance f h).1
  have := (o.apart f (tip_mem h)).2.2.2
  have := extra_cases s a
  have := f.spread _ (carrier_iff.mpr (Or.inl (tip_mem h))) _ o.carrier_mem
  unfold travel at *
  split at * <;> omega

theorem before (o : Owned s t a z) (f : Frame s t n P)
    (h : a ∈ heads s) (j : r ∈ heads s)
    (pos : 0 < D) (hop : D=r-a ∨ D=r-a+n) :
    3 ≤ D-travel n a z ∧ (D-travel n a z)%2=1 := by
  have := o.positions f h j
  obtain ⟨_,_,_,_⟩ := o.apart f (head_mem j)
  have := f.even
  unfold travel
  split <;> omega

end Owned
end SquareFold.Sites
