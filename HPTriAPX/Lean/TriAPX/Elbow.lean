module
public import TriAPX.SlotBudget

/-! Two elementary socket escape paths ending at local height -2.
The second passes above the strip before turning down on the right. -/
@[expose] public section
namespace TriAPX.Exit
variable {x y z l h : ℤ}

def bend (x y z t : ℤ) : Site :=
  if t ≤ z-x then (x+t,y) else (z,y+(z-x)-t)

def elbow (x y z : ℤ) (r : x < z) (u : -2 < y) : Route where
  len := z-x+y+2
  atTime := bend x y z
  nonneg := by omega
  step i a b := by
    unfold bend
    split_ifs <;> simp [Adj,dirs] <;> omega
  simple i a b j c d e := by
    unfold bend at e
    split_ifs at e <;> simp at e <;> omega

theorem elbow_ends (r : x < z) (u : -2 < y) :
    (elbow x y z r u).start = (x,y) ∧ (elbow x y z r u).finish = (z,-2) := by
  simp only [elbow,Route.start,Route.finish,bend]
  split_ifs <;> simp <;> omega

theorem elbow_sites (r : x < z) (u : -2 < y) {p : Site} (m : (elbow x y z r u).visits p) :
    (x ≤ p.1 ∧ p.1 ≤ z ∧ p.2 = y) ∨ (p.1 = z ∧ -2 ≤ p.2 ∧ p.2 ≤ y) := by
  obtain ⟨t,a,b,rfl⟩ := m
  simp only [elbow,bend] at b ⊢
  split <;> simp <;> omega

def overAt (y l h z t : ℤ) : Site :=
  if t ≤ l then (-1-t,y)
  else if t ≤ l+h-y then (-1-l,y+t-l)
  else bend (-1-l) h z (t-(l+h-y))

def over (y l h z : ℤ) (a : 0 ≤ y) (b : 0 < l) (c : y < h) (d : 0 ≤ z) : Route where
  len := l+h-y + (z+1+l) + h+2
  atTime := overAt y l h z
  nonneg := by omega
  step i u v := by
    unfold overAt bend
    split_ifs <;> simp [Adj,dirs] <;> omega
  simple i u v j r s e := by
    unfold overAt bend at e
    split_ifs at e <;> simp at e <;> omega

theorem over_ends (a : 0 ≤ y) (b : 0 < l) (c : y < h) (d : 0 ≤ z) :
    (over y l h z a b c d).start = (-1,y) ∧ (over y l h z a b c d).finish = (z,-2) := by
  simp only [over,Route.start,Route.finish,overAt,bend]
  split_ifs <;> simp <;> omega

theorem over_sites (a : 0 ≤ y) (b : 0 < l) (c : y < h) (d : 0 ≤ z) {p : Site}
    (m : (over y l h z a b c d).visits p) :
    (-1-l ≤ p.1 ∧ p.1 ≤ -1 ∧ p.2 = y) ∨ (p.1 = -1-l ∧ y ≤ p.2 ∧ p.2 ≤ h) ∨
    (-1-l ≤ p.1 ∧ p.1 ≤ z ∧ p.2 = h) ∨ (p.1 = z ∧ -2 ≤ p.2 ∧ p.2 ≤ h) := by
  obtain ⟨t,u,v,rfl⟩ := m
  simp only [over,overAt,bend] at v ⊢
  split_ifs <;> simp <;> omega

end TriAPX.Exit
