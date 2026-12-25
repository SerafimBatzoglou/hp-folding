module
public import TriAPX.FrontExample

/-! Serpentine traversal of horizontal intervals. Either orientation
is allowed on the first row. Each endpoint stays put or moves left
by one on descent. A primitive counts twice the number of sites. -/
@[expose] public section
namespace TriAPX

structure Raster where
  top : ℤ
  last : ℤ
  bias : ℤ
  lo : ℤ → ℤ
  hi : ℤ → ℤ
  total : ℤ → ℤ
  valid : 0 ≤ last
  room : ∀ i, 0 ≤ i → i ≤ last → lo i ≤ hi i
  change : ∀ i, 0 ≤ i → i < last →
    lo i-1 ≤ lo (i+1) ∧ lo (i+1) ≤ lo i ∧ hi i-1 ≤ hi (i+1) ∧ hi (i+1) ≤ hi i
  count : ∀ i, 0 ≤ i → i ≤ last → total (i+1) = total i + 2*(hi i-lo i+1)

namespace Raster
variable (A : Raster) {i : ℤ}

def entry (i : ℤ) := (if (i+A.bias)%2 = 0 then A.lo i else A.hi i,A.top-i)
def exit (i : ℤ) := (if (i+A.bias)%2 = 0 then A.hi i else A.lo i,A.top-i)
def onRow (i : ℤ) (z : Site) := z.2 = A.top-i ∧ A.lo i ≤ z.1 ∧ z.1 ≤ A.hi i

def row (l : 0 ≤ i) (u : i ≤ A.last) : Route where
  len := A.hi i-A.lo i
  atTime t := (if (i+A.bias)%2 = 0 then A.lo i+t else A.hi i-t,A.top-i)
  nonneg := sub_nonneg.mpr (A.room i l u)
  step t _ _ := by split <;> simp [Adj,dirs]
  simple x _ _ y _ _ e := by split at e <;> simp at e <;> exact e

theorem begin_row (l : 0 ≤ i) (u : i ≤ A.last) : (A.row l u).start = A.entry i := by
  simp [Route.start,row,entry]

theorem end_row (l : 0 ≤ i) (u : i ≤ A.last) : (A.row l u).finish = A.exit i := by
  simp [Route.finish,row,exit]

theorem sites (l : 0 ≤ i) (u : i ≤ A.last) (z : Site) :
    (A.row l u).visits z ↔ A.onRow i z := by
  rcases z with ⟨x,y⟩
  simp only [Route.visits,row,Prod.mk.injEq,onRow]
  constructor
  · rintro ⟨t,v,w,e,g⟩
    split at e <;> omega
  rintro ⟨e,v,w⟩
  by_cases a : (i+A.bias)%2 = 0
  · exact ⟨x-A.lo i,by omega,by omega,by rw [ite_eq_left a]; omega,e.symm⟩
  exact ⟨A.hi i-x,by omega,by omega,by rw [ite_eq_right a]; omega,e.symm⟩

theorem descend (l : 0 ≤ i) (u : i < A.last) : Adj (A.exit i) (A.entry (i+1)) := by
  have := A.change i l u
  simp [exit,entry,Adj,dirs]
  split_ifs <;> omega

end Raster
end TriAPX
