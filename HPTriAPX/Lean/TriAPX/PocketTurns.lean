module
public import TriAPX.PocketDeep

/-! Cross under the reserved rectangle and climb its left side.
The separate descent visits exactly one site in row H+1. -/
@[expose] public section
namespace TriAPX.Pocket
variable (A : Pocket)

def under : Route where
  len := A.b-A.l+2+A.H
  atTime t := (max (A.l-1) (A.b+1-t), A.r-A.H+max 0 (t-(A.b-A.l+2)))
  nonneg := by have := A.order; have := A.high; omega
  step t l h := by simp [Adj,dirs]; omega
  simple i l h j r u e := by simp only [Prod.mk.injEq] at e; omega

theorem under_ends : A.under.start = (A.b+1,A.r-A.H) ∧ A.under.finish = (A.l-1,A.r) := by
  have := A.high
  have := A.order
  simp only [Route.start,Route.finish,under,Prod.mk.injEq]
  omega

theorem under_sites (z : Site) : A.under.visits z ↔
    (z.2 = A.r-A.H ∧ A.l-1 ≤ z.1 ∧ z.1 ≤ A.b+1) ∨
    (A.r-A.H < z.2 ∧ z.2 ≤ A.r ∧ z.1 = A.l-1) := by
  have := A.high
  have := A.order
  rcases z with ⟨x,y⟩
  simp only [Route.visits,under,Prod.mk.injEq]
  constructor
  · rintro ⟨t,u,v,h⟩; omega
  rintro (h|h)
  · exact ⟨A.b+1-x,by omega,by omega,by omega⟩
  exact ⟨A.b-A.l+2+(y-(A.r-A.H)),by omega,by omega,by omega⟩

def drop : Route where
  len := A.l-1+A.H
  atTime t := (A.l-2-t,min (A.r-A.H) (A.r+A.l-2-t))
  nonneg := by have := A.left; have := A.high; omega
  step t l h := by simp [Adj,dirs]; omega
  simple i l h j r u e := by simp only [Prod.mk.injEq] at e; omega

theorem drop_ends : A.drop.start = (A.l-2,A.r-A.H) ∧
    A.drop.finish = (-A.H-1,A.r-A.H-1) := by
  have := A.left
  have := A.high
  simp only [Route.start,Route.finish,drop,Prod.mk.injEq]
  omega

theorem drop_sites (z : Site) : A.drop.visits z ↔
    (z.2 = A.r-A.H ∧ -A.H ≤ z.1 ∧ z.1 ≤ A.l-2) ∨
    (z.2 = A.r-A.H-1 ∧ z.1 = -A.H-1) := by
  have := A.left
  have := A.high
  rcases z with ⟨x,y⟩
  simp only [Route.visits,drop,Prod.mk.injEq]
  constructor
  · rintro ⟨t,u,v,h⟩; omega
  intro h
  exact ⟨A.l-2-x,by omega,by omega,by omega⟩

def bottom : Route where
  len := A.r-A.c
  atTime t := (-A.r+t,-A.r)
  nonneg := sub_nonneg.mpr A.endFit
  step t l h := by simp [Adj,dirs]
  simple i l h j r u e := by simp at e; exact e

theorem bottom_ends : A.bottom.start = (-A.r,-A.r) ∧ A.bottom.finish = (-A.c,-A.r) := by
  simp [Route.start,Route.finish,bottom]
  omega

theorem bottom_sites (z : Site) : A.bottom.visits z ↔
    z.2 = -A.r ∧ -A.r ≤ z.1 ∧ z.1 ≤ -A.c := by
  rcases z with ⟨x,y⟩
  simp only [Route.visits,bottom,Prod.mk.injEq]
  constructor
  · rintro ⟨t,u,v,h⟩; omega
  intro h
  exact ⟨x+A.r,by omega,by omega,by omega⟩

end TriAPX.Pocket
