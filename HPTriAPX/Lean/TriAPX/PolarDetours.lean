module
public import TriAPX.DiskFamily

/-! A polar horizontal run of prescribed even extra length. Four
steps replace two horizontal steps by going up, across, down, across.
The extra sites are strictly inside the horizontal interval. -/
@[expose] public section
namespace TriAPX.Patch

structure Detours where
  l : ℤ
  r : ℤ
  y : ℤ
  s : ℤ
  e : ℤ
  beginAt : l < s
  amount : 0 ≤ e
  parity : 2 ∣ e
  endAt : s+e ≤ r

namespace Detours
variable (D : Detours)

def point (i : ℤ) : Site :=
  if i < D.s-D.l then (D.l+i,D.y)
  else if i < D.s-D.l+2*D.e then
    let t := i-(D.s-D.l)
    (D.s+t/2,D.y+if t%4 = 1 ∨ t%4 = 2 then 1 else 0)
  else (D.l+i-D.e,D.y)

theorem step (i : ℤ) : Adj (D.point i) (D.point (i+1)) := by
  have := D.parity
  have := D.amount
  unfold point
  dsimp only
  split_ifs <;> simp [Adj,dirs] <;> omega

theorem one : Function.Injective D.point := by
  intro i j eq
  have := D.amount
  unfold point at eq
  dsimp only at eq
  split_ifs at eq <;> simp only [Prod.mk.injEq] at eq <;> omega

def run : Route where
  len := D.r-D.l+D.e
  atTime := D.point
  nonneg := by have := D.beginAt; have := D.amount; have := D.endAt; omega
  step i _ _ := D.step i
  simple _ _ _ _ _ _ eq := D.one eq

theorem ends : D.run.start = (D.l,D.y) ∧ D.run.finish = (D.r,D.y) := by
  have := D.beginAt
  have := D.amount
  have := D.endAt
  change D.point 0 = _ ∧ D.point (D.r-D.l+D.e) = _
  unfold point
  rw [ite_eq_left (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
  simp; omega

theorem sites {z : Site} (h : D.run.visits z) :
    D.l ≤ z.1 ∧ z.1 ≤ D.r ∧
    (z.2 = D.y ∨ (D.s ≤ z.1 ∧ z.1 < D.s+D.e ∧ z.2 = D.y+1)) := by
  have := D.beginAt
  have := D.amount
  have := D.endAt
  obtain ⟨i,l,r,rfl⟩ := h
  change i ≤ D.r-D.l+D.e at r
  simp only [run,point]
  split_ifs <;> simp <;> omega

end Detours
end TriAPX.Patch
