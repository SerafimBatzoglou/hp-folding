module
public import TriAPX.RackTime

/-! The two external leads share a shape. Extend the first or last
column of a downward detour, always traversing left to right. -/
@[expose] public section
namespace TriAPX.Slots

structure Lead where
  x : ℤ
  y : ℤ
  d : ℤ
  l : ℤ
  r : ℤ
  gap : x < y
  down : 0 < d
  left : 0 ≤ l
  right : 0 ≤ r

namespace Lead
variable (L : Lead)

def path : Route where
  len := L.l + 2*L.d + (L.y-L.x) + L.r
  atTime i := detour L.x L.y L.d (i-L.l)
  nonneg := by have := L.left; have := L.right; have := L.gap; have := L.down; omega
  step i _ _ := by
    have := L.gap
    unfold detour
    split_ifs <;> simp [Adj,dirs] <;> omega
  simple i _ _ j _ _ e := by
    have := L.gap
    unfold detour at e
    split_ifs at e <;> simp at e <;> omega

theorem ends : L.path.start = (L.x,L.l) ∧ L.path.finish = (L.y,L.r) := by
  have := L.gap
  have := L.down
  have := L.left
  have := L.right
  simp only [path,Route.start,Route.finish,detour]
  split_ifs <;> simp <;> omega

theorem sites {z : Site} (p : L.path.visits z) :
    L.x ≤ z.1 ∧ z.1 ≤ L.y ∧ -L.d ≤ z.2 ∧
      ((z.1 = L.x ∧ z.2 ≤ L.l) ∨ (z.1 = L.y ∧ z.2 ≤ L.r) ∨ z.2 = -L.d) := by
  obtain ⟨i,a,b,rfl⟩ := p
  have := L.gap
  simp only [path,detour] at b ⊢
  split_ifs <;> simp <;> omega

end Lead
end TriAPX.Slots
