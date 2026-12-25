module
public import TriAPX.SweepFill

/-! Interior connection G. The lower end of each leg is one step
above the corresponding endpoint of the translated sweep. -/
@[expose] public section
namespace TriAPX.Hex

structure Inset (S : Shell) where
  x : ℤ
  y : ℤ
  left : 0 < x
  gap : x < y
  right : y < S.w

namespace Inset
variable {S : Shell} (I : Inset S) {z : Site}

def sweep : Sweep where
  r := S.R-1
  a := I.x+S.a
  c := I.y+S.a
  pos := add_pos_of_pos_of_nonneg I.left S.left
  gap := add_lt_add_left I.gap _
  fits := by have := S.right; have := I.right; omega

def core := I.sweep.path.shift S.center

theorem ends : I.core.start = (I.y,-S.K-1) ∧ I.core.finish = (I.x,-S.K-1) := by
  change I.sweep.path.start+S.center = _ ∧ I.sweep.path.finish+S.center = _
  rw [I.sweep.path_ends.1,I.sweep.path_ends.2]
  simp [sweep,Shell.center]

theorem sites : I.core.visits z ↔
    gauge (z-S.center) < S.R ∧ -S.K-2*S.R+1 < z.2 ∧
      (z.2 = -S.K-1 → z.1 ≤ I.x ∨ I.y ≤ z.1) := by
  rw [core,Route.shifted,I.sweep.fill]
  simp only [Prod.snd_sub,Prod.fst_sub,sweep,Shell.center]
  omega

theorem below (h : I.core.visits z) : z.2 < -S.K := by
  have a := (I.sites.mp h).1
  simp only [gauge,abs_eq_max_neg,Shell.center,Prod.snd_sub,Prod.fst_sub] at a
  omega

theorem enter : (S.leg I.y).Follows I.core := by
  constructor
  · rw [I.ends.1]
    simp [Route.finish,Shell.leg,Adj,dirs]
    omega
  intro p h m
  exact (not_lt.mpr (S.leg_sites h).2.1) (I.below m)

def approach := (S.leg I.y).connect I.core I.enter

theorem leave : I.approach.Follows (S.leg I.x).reverse := by
  unfold approach
  constructor
  · rw [Route.connect_finish,Route.reverse_start,I.ends.2]
    simp [Route.finish,Shell.leg,Adj,dirs]
  intro p h m
  rw [Route.connect_visits] at h
  rw [Route.reverse_visits] at m
  obtain ⟨u,v,_⟩ := S.leg_sites m
  rcases h with h|h
  · exact I.gap.ne (u.symm.trans (S.leg_sites h).1)
  exact (not_lt.mpr v) (I.below h)

def path := I.approach.connect _ I.leave

theorem path_ends : I.path.start = (I.y,0) ∧ I.path.finish = (I.x,0) := by
  rw [path,Route.connect_start,Route.connect_finish,Route.reverse_finish,approach,Route.connect_start]
  simp [Shell.leg,Route.start]

theorem length : I.path.len = 3*S.R^2-4*S.R+3+2*S.K-(I.y-I.x) := by
  change S.K+1+I.sweep.path.len+1+S.K = _
  rw [Sweep.length]
  simp only [sweep]
  ring

theorem cases_of (m : I.path.visits z) :
    ((z.1 = I.x ∨ z.1 = I.y) ∧ -S.K ≤ z.2 ∧ z.2 ≤ 0) ∨ I.core.visits z := by
  rw [path,Route.connect_visits,approach,Route.connect_visits,Route.reverse_visits] at m
  rcases m with (e|e)|e
  · exact Or.inl ⟨Or.inr (S.leg_sites e).1,(S.leg_sites e).2⟩
  · exact Or.inr e
  exact Or.inl ⟨Or.inl (S.leg_sites e).1,(S.leg_sites e).2⟩

theorem separate (m : I.path.visits z) (h : S.boundary.visits z) : False := by
  apply S.clear h
  rcases I.cases_of m with ⟨a,b,_⟩|e
  · have := I.left
    have := I.gap
    have := I.right
    exact Or.inr (by omega)
  exact Or.inl (I.sites.mp e).1

end Inset
end TriAPX.Hex
