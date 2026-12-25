module
public import TriAPX.RowBody

/-! Attach a vertical descent and a diagonal return to a horizontal
body. The extreme abscissas certify both joins. -/
@[expose] public section
namespace TriAPX.Patch

structure RowWalk where
  y : ℤ
  l : ℤ
  r : ℤ
  low : y < -1
  space : l < r+y+1
  body : Across y l (r+y+1)

namespace RowWalk
variable (R : RowWalk) {z : Site}

def depth := -1-R.y
def down : Route where
  len := R.depth
  atTime i := (R.l,-1-i)
  nonneg := sub_nonneg.mpr R.low.le
  step i _ _ := by simp [Adj,dirs]
  simple i _ _ j _ _ h := by simpa using h

def diag : Route where
  len := R.depth
  atTime i := (R.r+R.y+1+i,R.y+i)
  nonneg := sub_nonneg.mpr R.low.le
  step i _ _ := by simp [Adj,dirs]
  simple i _ _ j _ _ h := by simpa using h

theorem downSites (h : R.down.visits z) : z.1 = R.l ∧ R.y ≤ z.2 ∧ z.2 ≤ -1 := by
  obtain ⟨t,l,r,rfl⟩ := h
  simp only [down,depth] at r ⊢
  exact ⟨trivial,by omega,by omega⟩

theorem diagonal (h : R.diag.visits z) :
    z.1-z.2 = R.r+1 ∧ R.y ≤ z.2 ∧ z.2 ≤ -1 ∧ R.r+R.y+1 ≤ z.1 ∧ z.1 ≤ R.r := by
  obtain ⟨t,l,r,rfl⟩ := h
  simp only [diag,depth] at r ⊢
  omega

theorem foot : R.down.finish = (R.l,R.y) := by
  simp [Route.finish,down,depth]

theorem first : R.down.Meets R.body.path where
  edge := R.foot.trans R.body.start.symm
  overlap z x v := by
    have l := (R.downSites x).1
    rw [R.foot]
    exact Prod.ext l ((R.body.sites v).2.2 (Or.inl l))

def entered := R.down.append R.body.path R.first

theorem second : R.entered.Meets R.diag where
  edge := by
    rw [entered,Route.append_finish,R.body.finish]
    simp [diag,Route.start]
  overlap _ m h := by
    rw [entered,Route.append_visits] at m
    rw [entered,Route.append_finish,R.body.finish]
    have a := R.diagonal h
    rcases m with p|p
    · have := R.space
      have := R.downSites p
      omega
    have e := le_antisymm (R.body.sites p).2.1 a.2.2.2.1
    exact Prod.ext e ((R.body.sites p).2.2 (Or.inr e))

def path := R.entered.append R.diag R.second

theorem ends : R.path.start = (R.l,-1) ∧ R.path.finish = (R.r,-1) := by
  rw [path,Route.append_start,Route.append_finish,entered,Route.append_start]
  simp [down,diag,Route.start,Route.finish,depth]
  omega

theorem length : R.path.len = R.depth+R.body.path.len+R.depth := rfl

theorem parts (m : R.path.visits z) :
    R.down.visits z ∨ R.body.path.visits z ∨ R.diag.visits z := by
  rwa [path,Route.append_visits,entered,Route.append_visits,or_assoc] at m

theorem read {x : ℤ} (lo : 0 ≤ x-R.depth) (hi : x-R.depth ≤ R.body.path.len) :
    R.path.atTime x = R.body.path.atTime (x-R.depth) := by
  have p : x ≤ R.entered.len := by
    change x ≤ R.depth+R.body.path.len
    omega
  rw [path,Route.earlier _ _ _ p]
  have q := Route.later _ _ R.first lo
  change R.entered.atTime (R.depth+(x-R.depth)) = _ at q
  rwa [add_sub_cancel] at q

end RowWalk
end TriAPX.Patch
