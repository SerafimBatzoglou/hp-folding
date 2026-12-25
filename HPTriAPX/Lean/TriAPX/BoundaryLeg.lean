module
public import TriAPX.LongArc

/-! Join a long arc to both L slots. Work relative to the slot line.
Parameter a measures the leftward displacement of the hexagon center. -/
@[expose] public section
namespace TriAPX.Hex

structure Shell where
  R : ℤ
  K : ℤ
  w : ℤ
  a : ℤ
  down : 0 < K
  left : 0 ≤ a
  gap : 0 < w
  right : a+w ≤ R

namespace Shell
variable (S : Shell) {z : Site}

def center : Site := (-S.a,-S.K-S.R)
def arc := (long S.left (lt_add_of_pos_right _ S.gap) S.right).shift S.center

theorem arc_len : S.arc.len = 6*S.R-S.w := by
  change 6*S.R-(S.a+S.w-S.a) = _
  omega

theorem arc_ends : S.arc.start = (0,-S.K) ∧ S.arc.finish = (S.w,-S.K) := by
  let P := long S.left (lt_add_of_pos_right _ S.gap) S.right
  have h : P.start = (S.a,S.R) ∧ P.finish = (S.a+S.w,S.R) := long_ends ..
  change P.start+S.center = _ ∧ P.finish+S.center = _
  rw [h.1,h.2]
  simp [center]

theorem arc_sites (m : S.arc.visits z) :
    gauge (z-S.center) = S.R ∧ z.2 ≤ -S.K ∧ (z.2 = -S.K → z.1 ≤ 0 ∨ S.w ≤ z.1) := by
  rw [arc,Route.shifted] at m
  obtain ⟨h,g⟩ := long_sites _ _ _ m
  refine ⟨h,?_⟩
  have t := gauge_le.mp h.le
  simp only [center,Prod.fst_sub,Prod.snd_sub] at g t
  omega

def leg (x : ℤ) : Route where
  len := S.K
  atTime i := (x,-i)
  nonneg := S.down.le
  step i _ _ := by simp [Adj,dirs]
  simple i _ _ j _ _ e := by simp at e; exact e

theorem leg_sites {x : ℤ} (m : (S.leg x).visits z) :
    z.1 = x ∧ -S.K ≤ z.2 ∧ z.2 ≤ 0 := by
  obtain ⟨t,l,r,rfl⟩ := m
  change t ≤ S.K at r
  exact ⟨rfl,by change -S.K ≤ -t; omega,by change -t ≤ 0; omega⟩

theorem begin_arc : (S.leg 0).Meets S.arc := by
  refine ⟨S.arc_ends.1.symm,?_⟩
  intro p u v
  obtain ⟨a,b,_⟩ := S.leg_sites u
  have := (S.arc_sites v).2.1
  exact Prod.ext a (le_antisymm this b)

def around := (S.leg 0).append S.arc S.begin_arc

theorem end_arc : S.around.Meets (S.leg S.w).reverse := by
  unfold around
  constructor
  · rw [Route.append_finish,Route.reverse_start]
    exact S.arc_ends.2
  intro p u v
  rw [Route.append_visits] at u
  rw [Route.append_finish,S.arc_ends.2]
  rw [Route.reverse_visits] at v
  obtain ⟨a,b,_⟩ := S.leg_sites v
  rcases u with e|e
  · have := (S.leg_sites e).1
    have := S.gap
    omega
  exact Prod.ext a (le_antisymm (S.arc_sites e).2.1 b)

def boundary := S.around.append (S.leg S.w).reverse S.end_arc

theorem endpoints : S.boundary.start = (0,0) ∧ S.boundary.finish = (S.w,0) := by
  rw [boundary,Route.append_start,Route.append_finish,Route.reverse_finish,around,Route.append_start]
  simp [leg,Route.start]

theorem length : S.boundary.len = 6*S.R-S.w+2*S.K := by
  change S.K+S.arc.len+S.K = _
  rw [S.arc_len]
  omega

theorem cases_of (m : S.boundary.visits z) :
    ((z.1 = 0 ∨ z.1 = S.w) ∧ -S.K ≤ z.2 ∧ z.2 ≤ 0) ∨
    (gauge (z-S.center) = S.R ∧ z.2 ≤ -S.K ∧ (z.2 = -S.K → z.1 ≤ 0 ∨ S.w ≤ z.1)) := by
  rw [boundary,Route.append_visits,around,Route.append_visits,Route.reverse_visits] at m
  rcases m with (e|e)|e
  · exact Or.inl ⟨Or.inl (S.leg_sites e).1,(S.leg_sites e).2⟩
  · exact Or.inr (S.arc_sites e)
  exact Or.inl ⟨Or.inr (S.leg_sites e).1,(S.leg_sites e).2⟩

theorem clear (m : S.boundary.visits z)
    (p : gauge (z-S.center) < S.R ∨ (0 < z.1 ∧ z.1 < S.w ∧ -S.K ≤ z.2)) : False := by
  rcases p with p|p
  · rcases S.cases_of m with h|h
    · simp only [gauge,center,Prod.snd_sub,Prod.fst_sub,abs_eq_max_neg] at p
      omega
    omega
  rcases S.cases_of m with h|h <;> omega

end Shell
end TriAPX.Hex
