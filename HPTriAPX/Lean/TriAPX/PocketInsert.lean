module
public import TriAPX.PocketFill

/-! Prepend any simple drawing inside the reserved rectangle. The
backbone reads the sweep and then the drawing in reverse order. -/
@[expose] public section
namespace TriAPX.Pocket
variable (A : Pocket)

structure Insert where
  path : Route
  x : ℤ
  start : path.start = (x,A.r)
  finish : path.finish = (A.b,A.r)
  contained : ∀ z, path.visits z → A.box z

theorem inside {z : Site} (m : A.box z) : gauge z ≤ A.r := by
  have := A.left
  have := A.right
  have := A.low
  have := A.high
  simp only [gauge,abs_eq_max_neg]
  unfold box at m
  omega

namespace Insert
variable {A} (I : A.Insert)

theorem follows : I.path.Follows A.path := by
  constructor
  · rw [I.finish,A.ends.1]
    simp [Adj,dirs]
  intro z x y
  exact (A.fill z |>.mp y).2.1 (I.contained z x)

def whole := I.path.connect A.path I.follows
def reading := I.whole.reverse

theorem ends : I.reading.start = (-A.c,-A.r) ∧ I.reading.finish = (I.x,A.r) := by
  rw [reading,Route.reverse_start,Route.reverse_finish,whole,Route.connect_start,
    Route.connect_finish,I.start,A.ends.2]
  exact ⟨rfl,rfl⟩

theorem sites (z : Site) : I.reading.visits z ↔
    I.path.visits z ∨ (gauge z ≤ A.r ∧ ¬A.box z ∧ ¬A.omitted z) := by
  rw [reading,Route.reverse_visits,whole,Route.connect_visits,A.fill]

theorem bounded {z : Site} (h : I.reading.visits z) : gauge z ≤ A.r := by
  rcases (I.sites z).mp h with x|x
  · exact A.inside (I.contained z x)
  exact x.1

theorem length : I.reading.len = I.path.len + (3*A.r^2+3*A.r+1-A.area-A.waste) := by
  change I.path.len+1+A.path.len = _
  rw [←A.length]
  omega

theorem read (t : ℤ) (l : 0 ≤ t) :
    I.reading.atTime (A.path.len+1+t) = I.path.reverse.atTime t := by
  change I.whole.atTime (I.path.len+1+A.path.len-(A.path.len+1+t)) = I.path.atTime (I.path.len-t)
  rw [show I.path.len+1+A.path.len-(A.path.len+1+t) = I.path.len-t by omega]
  exact Route.connect_left _ _ _ (by omega)

theorem mass {E R : ℤ} (size : R = A.r+1) (big : 10 ≤ E)
    (small : 10*A.area ≤ E*R) : 3*R^2-E*R < I.reading.len := by
  have := A.mass size big small
  have := I.path.nonneg
  change _ < I.path.len+1+A.path.len
  omega

end Insert

def straight {x : ℤ} (l : A.l ≤ x) (u : x ≤ A.b) : A.Insert where
  path := {
    len := A.b-x
    atTime t := (x+t,A.r)
    nonneg := by omega
    step := by intros; simp [Adj,dirs]
    simple := by intros; simp_all only [Prod.mk.injEq]; omega }
  x := x
  start := by simp [Route.start]
  finish := by simp [Route.finish]
  contained := by
    rintro z ⟨t,a,b,rfl⟩
    have := A.high
    simp only [box] at *
    omega

end TriAPX.Pocket
