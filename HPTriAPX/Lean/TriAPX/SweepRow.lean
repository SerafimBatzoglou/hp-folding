module
public import TriAPX.Connect

/-! Coordinates relative to the disk center. Number rows from zero
at the top. Keep the leftmost site for the return path. -/
@[expose] public section
namespace TriAPX

structure Sweep where
  r : ℤ
  a : ℤ
  c : ℤ
  pos : 0 < a
  gap : a < c
  fits : c ≤ r

namespace Sweep
variable (S : Sweep) {i : ℤ}

theorem large : 2 ≤ S.r := by have := S.gap; have := S.pos; have := S.fits; omega

def lo (i : ℤ) := max (-S.r) (-i)
def hi (i : ℤ) := min S.r (2*S.r-i)
def first (i : ℤ) := if i = 0 then S.c else S.lo i+1
def width (i : ℤ) := S.hi i-S.lo i

theorem endpoints (u : 0 ≤ i) (v : i < 2*S.r) :
    S.lo i < S.first i ∧ S.first i ≤ S.hi i ∧ (i = 0 → S.first i = S.c) := by
  have := S.large
  have := S.pos
  have := S.gap
  have := S.fits
  unfold first lo hi
  split <;> omega

theorem inside {x : ℤ} (u : 0 ≤ i) (v : i ≤ 2*S.r)
    (l : S.lo i ≤ x) (h : x ≤ S.hi i) : gauge (x,S.r-i) ≤ S.r := by
  unfold lo at l
  unfold hi at h
  simp only [gauge,abs_eq_max_neg]
  omega

def row (i : ℤ) (u : 0 ≤ i) (v : i < 2*S.r) : Route where
  len := S.hi i-S.first i
  atTime t := (if i%2 = 0 then S.first i+t else S.hi i-t,S.r-i)
  nonneg := sub_nonneg.mpr (S.endpoints u v).2.1
  step t _ _ := by split <;> simp [Adj,dirs]
  simple x _ _ y _ _ e := by split at e <;> simp at e <;> exact e

theorem row_start (u : 0 ≤ i) (v : i < 2*S.r) :
    (S.row i u v).start = (if i%2 = 0 then S.first i else S.hi i,S.r-i) := by
  simp [Route.start,row]

theorem row_finish (u : 0 ≤ i) (v : i < 2*S.r) :
    (S.row i u v).finish = (if i%2 = 0 then S.hi i else S.first i,S.r-i) := by
  simp [Route.finish,row]

theorem row_sites {z : Site} (u : 0 ≤ i) (v : i < 2*S.r) :
    (S.row i u v).visits z ↔ z.2 = S.r-i ∧ S.first i ≤ z.1 ∧ z.1 ≤ S.hi i := by
  rcases z with ⟨x,y⟩
  simp only [Route.visits,row,Prod.mk.injEq]
  constructor
  · rintro ⟨t,l,h,e,g⟩
    split at e <;> omega
  rintro ⟨e,l,h⟩
  by_cases a : i%2 = 0
  · exact ⟨x-S.first i,by omega,by omega,by rw [ite_eq_left a]; omega,e.symm⟩
  exact ⟨S.hi i-x,by omega,by omega,by rw [ite_eq_right a]; omega,e.symm⟩

theorem descent (u : 0 ≤ i) (v : i+1 < 2*S.r) :
    Adj (S.row i u (by omega)).finish (S.row (i+1) (by omega) v).start := by
  rw [S.row_finish,S.row_start]
  unfold first hi lo
  split_ifs <;> simp [Adj,dirs] <;> omega

end Sweep
end TriAPX
