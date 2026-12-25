module
public import TriAPX.EastExit

/-! From the previous gate terminal travel horizontally at -T, then
rise and traverse a padded upper route. Also used after the final gate. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions
variable (P : Dimensions)

def climb (x : ℤ) : Route where
  len := P.T-1
  atTime i := (x,-P.T+i)
  nonneg := by have := P.threshold; omega
  step := by intros; simp [Adj,dirs]
  simple := by intros; simp_all

theorem climbEnds (x : ℤ) :
    (P.climb x).start = (x,-P.T) ∧ (P.climb x).finish = (x,-1) := by
  simp only [climb,Route.start,Route.finish,Prod.mk.injEq]
  exact ⟨⟨trivial,by ring⟩,⟨trivial,by ring⟩⟩

theorem climbSites {x : ℤ} {z : Site} (m : (P.climb x).visits z) :
    z.1 = x ∧ -P.T ≤ z.2 ∧ z.2 ≤ -1 := by
  obtain ⟨t,l,r,rfl⟩ := m
  simp only [climb] at r ⊢
  exact ⟨trivial,by omega,by omega⟩

structure Ascent (P : Dimensions) (x z : ℤ) where
  y : ℤ
  left : x < y
  right : y < z
  upper : Across (-1) y z
  high : ∀ {p}, upper.path.visits p → -2 ≤ p.2 ∧ p.2 ≤ -1

namespace Ascent
variable {P} {x z : ℤ} (B : P.Ascent x z) {p : Site}

def base := Across.flat (-P.T) B.left.le

theorem rise : B.base.path.Meets (P.climb B.y) where
  edge := B.base.finish.trans (P.climbEnds _).1.symm
  overlap p m n := by
    rw [B.base.finish]
    exact Prod.ext (P.climbSites n).1 (Across.flatSites B.left.le m).2.2

def approach := B.base.path.append _ B.rise

theorem approachSites (m : B.approach.visits p) :
    x ≤ p.1 ∧ p.1 ≤ B.y ∧ -P.T ≤ p.2 ∧ p.2 ≤ -1 ∧ (p.1 = x → p.2 = -P.T) := by
  rw [approach,Route.append_visits] at m
  have := P.threshold
  have := B.left
  rcases m with h|h
  · have := Across.flatSites B.left.le h; omega
  have := P.climbSites h; omega

theorem above : B.approach.Meets B.upper.path where
  edge := by rw [approach,Route.append_finish,(P.climbEnds _).2,B.upper.start]
  overlap p m n := by
    rw [approach,Route.append_finish,(P.climbEnds _).2]
    have e := le_antisymm (B.approachSites m).2.1 (B.upper.sites n).1
    exact Prod.ext e ((B.upper.sites n).2.2 (Or.inl e))

def path := B.approach.append _ B.above

theorem ends : B.path.start = (x,-P.T) ∧ B.path.finish = (z,-1) := by
  rw [path,Route.append_start,Route.append_finish,approach,Route.append_start]
  exact ⟨B.base.start,B.upper.finish⟩

theorem sites (m : B.path.visits p) :
    x ≤ p.1 ∧ p.1 ≤ z ∧ -P.T ≤ p.2 ∧ p.2 ≤ -1 ∧
    (p.1 = x → p.2 = -P.T) ∧ (p.1 = z → p.2 = -1) ∧ (p.2 = -P.T → p.1 ≤ B.y) := by
  rw [path,Route.append_visits] at m
  have := P.threshold
  have := B.left
  have := B.right
  rcases m with h|h
  · have := B.approachSites h; omega
  have := B.high h
  have := B.upper.sites h
  omega

theorem length : B.path.len = B.y-x+(P.T-1)+B.upper.path.len := rfl

theorem read {t : ℤ} (l : 0 ≤ t) :
    B.path.atTime (B.y-x+(P.T-1)+t) = B.upper.path.atTime t :=
  Route.later _ _ B.above l

end Ascent
end TriAPX.Patch.Dimensions
