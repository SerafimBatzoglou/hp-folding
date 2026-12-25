module
public import TriAPX.PocketTurns

/-! Join all six parts with one lattice step at each junction.
Disjointness checks use the full visited sets of the earlier path. -/
@[expose] public section
namespace TriAPX.Pocket
variable (A : Pocket)

theorem into_under : A.east.all.path.Follows A.under := by
  constructor
  · rw [A.east_ends.2,A.under_ends.1]
    simp [Adj,dirs]
  intro z x y
  have := (A.east_sites z).mp x
  have := (A.under_sites z).mp y
  have := A.order
  omega

def corner := A.east.all.path.connect A.under A.into_under

theorem into_west : A.corner.Follows A.west.all.path := by
  unfold corner
  constructor
  · rw [Route.connect_finish,A.under_ends.2,A.west_ends.1]
    simp [Adj,dirs]
  intro z x y
  rw [Route.connect_visits,A.east_sites,A.under_sites] at x
  have := (A.west_sites z).mp y
  have := A.order
  omega

def around := A.corner.connect A.west.all.path A.into_west

theorem into_drop : A.around.Follows A.drop := by
  unfold around
  constructor
  · rw [Route.connect_finish,A.west_ends.2,A.drop_ends.1]
    simp [Adj,dirs]
  intro z x y
  rw [Route.connect_visits,corner,Route.connect_visits,A.east_sites,A.under_sites,
    A.west_sites] at x
  have := (A.drop_sites z).mp y
  omega

def upper := A.around.connect A.drop A.into_drop

theorem upper_sites (z : Site) : A.upper.visits z ↔
    (A.r-A.H < z.2 ∧ z.2 ≤ A.r ∧ z.2-A.r ≤ z.1 ∧ z.1 ≤ A.r ∧
      (z.1 < A.l ∨ A.b < z.1)) ∨
    (z.2 = A.r-A.H ∧ -A.H ≤ z.1 ∧ z.1 ≤ A.b+1) ∨
    (z.2 = A.r-A.H-1 ∧ z.1 = -A.H-1) := by
  rw [upper,Route.connect_visits,around,Route.connect_visits,corner,Route.connect_visits,
    A.east_sites,A.under_sites,A.west_sites,A.drop_sites]
  have := A.order
  have := A.left
  have := A.right
  have := A.high
  omega

theorem into_bottom : A.deep.all.path.Follows A.bottom := by
  constructor
  · rw [A.deep_ends.2,A.bottom_ends.1]
    simp [Adj,dirs]
    omega
  intro z x y
  have := (A.deep_sites z).mp x
  have := (A.bottom_sites z).mp y
  omega

def lower := A.deep.all.path.connect A.bottom A.into_bottom

theorem into_lower : A.upper.Follows A.lower := by
  constructor
  · rw [upper,Route.connect_finish,A.drop_ends.2,lower,Route.connect_start,A.deep_ends.1]
    simp [Adj,dirs]
    omega
  intro z x y
  rw [lower,Route.connect_visits,A.deep_sites,A.bottom_sites] at y
  have := (A.upper_sites z).mp x
  have := A.low
  have := A.high
  omega

def path := A.upper.connect A.lower A.into_lower

theorem ends : A.path.start = (A.b+1,A.r) ∧ A.path.finish = (-A.c,-A.r) := by
  rw [path,Route.connect_start,Route.connect_finish,upper,Route.connect_start,around,
    Route.connect_start,corner,Route.connect_start,lower,Route.connect_finish]
  exact ⟨A.east_ends.1,A.bottom_ends.2⟩

end TriAPX.Pocket
