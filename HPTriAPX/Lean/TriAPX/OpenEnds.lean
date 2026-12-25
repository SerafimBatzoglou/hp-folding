module
public import TriAPX.DrawnText

/-! A finite route with free horizontal access on the left and right
extends to an injective lattice path on all integer times. -/
@[expose] public section
namespace TriAPX.Route
variable (P : Route) (x y : ℤ)

structure Access : Prop where
  left : P.start = (x,0)
  right : P.finish = (y,0)
  order : x < y
  clear : ∀ z, P.visits z → z.2 = 0 → x ≤ z.1 ∧ z.1 ≤ y

def rays (t : ℤ) : Site :=
  if t < 0 then (x+t,0) else if t ≤ P.len then P.atTime t else (y+(t-P.len),0)

theorem rays_eq {t : ℤ} (l : 0 ≤ t) (r : t ≤ P.len) : P.rays x y t = P.atTime t := by
  rw [rays,ite_eq_right (by omega),ite_eq_left r]

namespace Access
variable {P x y} (h : P.Access x y)
include h

theorem step (i : ℤ) : Adj (P.rays x y i) (P.rays x y (i+1)) := by
  have a : P.atTime 0 = (x,0) := h.left
  have b : P.atTime P.len = (y,0) := h.right
  have := P.nonneg
  by_cases l : i < -1
  · simp [rays,show i < 0 by omega,show i+1 < 0 by omega,Adj,dirs]
  by_cases g : i = -1
  · subst i
    simp [rays,a,P.nonneg,Adj,dirs]
  by_cases c : i < P.len
  · rw [P.rays_eq x y (by omega) c.le,P.rays_eq x y (by omega) (by omega)]
    exact P.step i (by omega) c
  by_cases e : i = P.len
  · subst i
    rw [P.rays_eq x y P.nonneg le_rfl,b,rays,ite_eq_right (by omega),ite_eq_right (by omega)]
    simp [Adj,dirs]
  rw [rays,rays,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by omega)]
  simp [Adj,dirs]

theorem simple : Function.Injective (P.rays x y) := by
  have safe (i : ℤ) (a : 0 ≤ i) (b : i ≤ P.len) (u : ℤ) (eq : P.atTime i = (u,0)) :
      x ≤ u ∧ u ≤ y :=
    h.clear _ ⟨i,a,b,eq⟩ rfl
  have := h.order
  have := P.nonneg
  intro i j e
  unfold rays at e
  split_ifs at e
  · simp at e; omega
  · have := safe j (by omega) (by omega) _ e.symm; omega
  · simp at e; omega
  · have := safe i (by omega) (by omega) _ e; omega
  · exact P.simple _ (by omega) (by omega) _ (by omega) (by omega) e
  · have := safe i (by omega) (by omega) _ e; omega
  · simp at e; omega
  · have := safe j (by omega) (by omega) _ e.symm; omega
  simp at e
  omega

end Access
end TriAPX.Route
