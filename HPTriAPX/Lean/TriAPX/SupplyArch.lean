module
public import TriAPX.SupplyRise

/-! Return to height -T and approach the left terminal of the gate.
The initial and final verticals are strictly inside the horizontal span. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions.Ascent
variable {P : Dimensions} {x z w : ℤ} (B : P.Ascent x z) (h : z < w) {p : Site}

theorem descend : B.path.Meets (P.climb z).reverse where
  edge := by rw [B.ends.2,Route.reverse_start,(P.climbEnds _).2]
  overlap p m n := by
    rw [Route.reverse_visits] at n
    rw [B.ends.2]
    have e := (P.climbSites n).1
    exact Prod.ext e ((B.sites m).2.2.2.2.2.1 e)

def down := B.path.append _ B.descend

theorem downSites (m : B.down.visits p) :
    x ≤ p.1 ∧ p.1 ≤ z ∧ -P.T ≤ p.2 ∧ p.2 ≤ -1 ∧ (p.1 = x → p.2 = -P.T) := by
  rw [down,Route.append_visits,Route.reverse_visits] at m
  rcases m with m|m
  · have := B.sites m; omega
  have := B.left
  have := B.right
  have := P.climbSites m
  omega

theorem last : B.down.Meets (Across.flat (-P.T) h.le).path where
  edge := by
    rw [down,Route.append_finish,Route.reverse_finish,(P.climbEnds _).1,Across.start]
  overlap p m n := by
    rw [down,Route.append_finish,Route.reverse_finish,(P.climbEnds _).1]
    have g := Across.flatSites h.le n
    exact Prod.ext (le_antisymm (B.downSites m).2.1 g.1) g.2.2

def arch : Across (-P.T) x w where
  path := B.down.append _ (B.last h)
  start := by rw [Route.append_start,down,Route.append_start,B.ends.1]
  finish := (Route.append_finish ..).trans (Across.flat (-P.T) h.le).finish
  sites m := by
    rw [Route.append_visits] at m
    have := B.left
    have := B.right
    rcases m with n|n
    · have := B.downSites n; omega
    have := Across.flatSites h.le n
    omega

theorem archSites (m : (B.arch h).path.visits p) :
    -P.T ≤ p.2 ∧ p.2 ≤ -1 := by
  rw [arch,Route.append_visits] at m
  rcases m with n|n
  · have := B.downSites n; omega
  have := Across.flatSites h.le n
  have := P.threshold
  omega

theorem archLen : (B.arch h).path.len = B.path.len+(P.T-1)+(w-z) := rfl

theorem archRead {t : ℤ} (l : 0 ≤ t) (r : t ≤ B.upper.path.len) :
    (B.arch h).path.atTime (B.y-x+(P.T-1)+t) = B.upper.path.atTime t := by
  have v : B.y-x+(P.T-1)+t ≤ B.path.len := by rw [B.length]; omega
  have e : B.path.len ≤ B.down.len := le_add_of_nonneg_right (P.climb z).reverse.nonneg
  rw [arch,Route.earlier _ _ _ (v.trans e),down,Route.earlier _ _ _ v,B.read l]

end TriAPX.Patch.Dimensions.Ascent
