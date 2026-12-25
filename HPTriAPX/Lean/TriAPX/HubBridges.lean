module
public import TriAPX.FrameTurn

/-! Three arcs of the small hexagon, in global coordinates. -/
@[expose] public section
namespace TriAPX.Hub
variable (H : Hub) {z : Site}

def lead : Route where
  len := H.K-H.e-1
  atTime i := (H.K,1+i)
  nonneg := by have := H.gap; omega
  step _ _ _ := by simp [Adj,dirs]
  simple _ _ _ _ _ _ e := by simp at e; exact e

theorem lead_ends : H.lead.start = (H.K,1) ∧ H.lead.finish = (H.K,H.K-H.e) := by
  simp [lead,Route.start,Route.finish]

theorem lead_sites (m : H.lead.visits z) :
    z.1 = H.K ∧ 1 ≤ z.2 ∧ z.2 ≤ H.K-H.e ∧ gauge z ≤ H.K := by
  obtain ⟨i,a,b,rfl⟩ := m
  have := H.pos
  refine ⟨rfl,?_⟩
  simp only [lead,gauge_le] at b ⊢
  omega

def north : Route where
  len := 2*(H.K-H.e)
  atTime i := (H.K-H.e-i,min H.K (2*H.K-H.e-i))
  nonneg := by have := H.gap; omega
  step i l r := by simp [Adj,dirs]; omega
  simple _ _ _ _ _ _ e := by simp at e; omega

def south : Route where
  len := 2*(H.K-H.e)
  atTime i := (max (-H.K) (i-2*H.K+H.e),max (-H.K) (-H.e-i))
  nonneg := by have := H.gap; omega
  step i l r := by simp [Adj,dirs]; omega
  simple _ _ _ _ _ _ e := by simp at e; omega

theorem north_ends :
    H.north.start = (H.K-H.e,H.K) ∧ H.north.finish = (H.e-H.K,H.e) := by
  have := H.gap
  simp [north,Route.start,Route.finish]
  omega

theorem south_ends :
    H.south.start = (-H.K,-H.e) ∧ H.south.finish = (-H.e,-H.K) := by
  have := H.gap
  simp [south,Route.start,Route.finish]
  omega

theorem north_sites (m : H.north.visits z) :
    H.e-H.K ≤ z.1 ∧ z.1 ≤ H.K-H.e ∧ H.e ≤ z.2 ∧ gauge z = H.K := by
  obtain ⟨i,a,b,rfl⟩ := m
  have := H.pos
  simp only [north,gauge,abs_eq_max_neg] at b ⊢
  omega

theorem south_sites (m : H.south.visits z) :
    z.1 ≤ -H.e ∧ z.2 ≤ -H.e ∧ gauge z = H.K := by
  obtain ⟨i,a,b,rfl⟩ := m
  have := H.pos
  simp only [south,gauge,abs_eq_max_neg] at b ⊢
  omega

end TriAPX.Hub
