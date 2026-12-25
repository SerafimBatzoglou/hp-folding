module
public import TriAPX.RackJoin

/-! The long arc of the outer hexagon. Start at (a,R), finish at (b,R)
and omit the open segment between them. Allow a positive initial offset
so this same arc works for both the frame and a sliding local unit. -/
@[expose] public section
namespace TriAPX.Hex

def rim (R q : ℤ) : Site :=
  if q ≤ 0 then (-q,R)
  else if q ≤ R then (-q,R-q)
  else if q ≤ 2*R then (-R,R-q)
  else if q ≤ 3*R then (q-3*R,-R)
  else if q ≤ 4*R then (q-3*R,q-4*R)
  else if q ≤ 5*R then (R,q-4*R)
  else (6*R-q,R)

variable {R a b i j : ℤ}

theorem rim_step (h : 0 < R) (i : ℤ) : Adj (rim R i) (rim R (i+1)) := by
  unfold rim
  split_ifs <;> simp [Adj,dirs] <;> omega

theorem rim_simple (h : 0 < R) (r : i ≤ 6*R) (v : j ≤ 6*R) (sep : |j-i| < 6*R) (eq : rim R i = rim R j) : i = j := by
  rw [abs_lt] at sep
  unfold rim at eq
  split_ifs at eq <;> simp only [Prod.mk.injEq] at eq <;> omega

theorem rim_shape (l : 0 ≤ a) (p : a < b) (r : b ≤ R) (u : -a ≤ i) (v : i ≤ 6*R-b) :
    gauge (rim R i) = R ∧ ((rim R i).2 = R → (rim R i).1 ≤ a ∨ b ≤ (rim R i).1) := by
  unfold rim
  split_ifs <;> simp [gauge,abs_eq_max_neg] <;> omega

def long (l : 0 ≤ a) (p : a < b) (r : b ≤ R) : Route where
  len := 6*R-(b-a)
  atTime t := rim R (t-a)
  nonneg := by omega
  step t _ _ := by
    rw [show t+1-a=t-a+1 by omega]
    exact rim_step (by omega) _
  simple i u v j x y e := by
    have := rim_simple (R := R) (i := i-a) (j := j-a) (by omega) (by omega) (by omega)
      (by rw [abs_lt]; omega) e
    omega

theorem long_ends (l : 0 ≤ a) (p : a < b) (r : b ≤ R) :
    (long l p r).start = (a,R) ∧ (long l p r).finish = (b,R) := by
  simp only [Route.start,Route.finish,long,rim]
  split_ifs <;> first | omega | (simp; omega)

theorem long_sites (l : 0 ≤ a) (p : a < b) (r : b ≤ R) {z : Site}
    (m : (long l p r).visits z) : gauge z = R ∧ (z.2 = R → z.1 ≤ a ∨ b ≤ z.1) := by
  obtain ⟨t,u,v,rfl⟩ := m
  change t ≤ 6*R-(b-a) at v
  exact rim_shape l p r (i := t-a) (by omega) (by omega)

end TriAPX.Hex
