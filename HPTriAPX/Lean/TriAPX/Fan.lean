module
public import TriAPX.EscapedVisit

/-! A descending connection with one rightward leg, possibly of
length zero. The turn height increases with the exit number. -/
@[expose] public section
namespace TriAPX

structure Fan where
  x : ℤ
  y : ℤ
  h : ℤ
  b : ℤ
  right : x ≤ y
  up : 0 < b
  down : b < h

namespace Fan
variable (A B : Fan)

def point (i : ℤ) : Site :=
  if i ≤ A.h-A.b then (A.x,A.h-i)
  else if i ≤ A.h-A.b+(A.y-A.x) then (A.x+(i-(A.h-A.b)),A.b)
  else (A.y,A.h+(A.y-A.x)-i)

def route : Route where
  len := A.h+(A.y-A.x)
  atTime := A.point
  nonneg := by have := A.right; have := A.down; have := A.up; omega
  step i l r := by
    have := A.right
    unfold point
    split_ifs <;> simp [Adj,dirs] <;> omega
  simple i l r j u v e := by
    have := A.right
    unfold point at e
    split_ifs at e <;> simp at e <;> omega

theorem start : A.route.start = (A.x,A.h) := by
  have := A.down
  simp only [route,Route.start,point,ite_eq_left (show 0 ≤ A.h-A.b by omega),sub_zero]

theorem finish : A.route.finish = (A.y,0) := by
  have := A.up
  have := A.right
  simp only [route,Route.finish,point]
  split_ifs <;> simp <;> omega

structure InPath (z : Site) : Prop where
  left : A.x ≤ z.1
  right : z.1 ≤ A.y
  bottom : 0 ≤ z.2
  top : z.2 ≤ A.h
  high : A.b < z.2 → z.1 = A.x
  low : z.2 < A.b → z.1 = A.y

theorem sites {z : Site} (m : A.route.visits z) : A.InPath z := by
  obtain ⟨i,l,r,rfl⟩ := m
  have := A.up
  have := A.right
  have := A.down
  simp only [route,point] at r ⊢
  split_ifs <;> constructor <;> simp <;> omega

theorem disjoint {z : Site} (a : A.x < B.x) (b : A.y < B.y) (c : A.b < B.b)
    (m : A.route.visits z) (n : B.route.visits z) : False := by
  obtain ⟨_,x,_,_,u,_⟩ := A.sites m
  obtain ⟨y,_,_,_,_,v⟩ := B.sites n
  omega

end Fan

namespace Route
variable (A : Route) (v : Site)

def shift : Route where
  len := A.len
  atTime i := A.atTime i + v
  nonneg := A.nonneg
  step i l r := by
    rw [Adj,add_sub_add_right_eq_sub]
    exact A.step _ l r
  simple i l r j a b e := A.simple _ l r _ a b (add_right_cancel e)

theorem shifted {z : Site} : (A.shift v).visits z ↔ A.visits (z-v) := by
  simp only [visits,shift,eq_sub_iff_add_eq]

end Route
end TriAPX
