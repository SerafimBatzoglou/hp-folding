module
public import TriAPX.Raster

/-! Descend by one edge at each turn. The site and step counts
are preserved under concatenation, including one-site rows. -/
@[expose] public section
namespace TriAPX.Raster
variable (A : Raster)

def covers (i : ℤ) (z : Site) := ∃ j, 0 ≤ j ∧ j ≤ i ∧ A.onRow j z

structure Partial (i : ℤ) where
  path : Route
  start : path.start = A.entry 0
  finish : path.finish = A.exit i
  sites : ∀ z, path.visits z ↔ A.covers i z
  clock : 2*(path.len+1) = A.total (i+1)-A.total 0

def first : A.Partial 0 where
  path := A.row le_rfl A.valid
  start := A.begin_row ..
  finish := A.end_row ..
  sites z := by
    rw [A.sites]
    refine ⟨fun h => ⟨0,le_rfl,le_rfl,h⟩,?_⟩
    rintro ⟨j,l,u,m⟩
    obtain rfl := le_antisymm u l
    exact m
  clock := by
    have := A.count 0 le_rfl A.valid
    change 2*(A.hi 0 - A.lo 0 + 1) = _
    omega

namespace Partial
variable {A} {i : ℤ} (P : A.Partial i) (l : 0 ≤ i) (u : i < A.last)

theorem follows : P.path.Follows (A.row (i := i+1) (by omega) (by omega)) := by
  constructor
  · rw [P.finish,A.begin_row]
    exact A.descend l u
  intro z x y
  obtain ⟨j,_,_,v,_,_⟩ := (P.sites z).mp x
  have := ((A.sites _ _ z).mp y).1
  omega

def more : A.Partial (i+1) where
  path := P.path.connect _ (P.follows l u)
  start := by rw [Route.connect_start,P.start]
  finish := by rw [Route.connect_finish,A.end_row]
  sites z := by
    rw [Route.connect_visits,P.sites,A.sites]
    constructor
    · rintro (⟨j,a,b,m⟩|m)
      · exact ⟨j,a,by omega,m⟩
      exact ⟨i+1,by omega,le_rfl,m⟩
    rintro ⟨j,a,b,m⟩
    by_cases g : j ≤ i
    · exact Or.inl ⟨j,a,g,m⟩
    obtain rfl := show j = i+1 by omega
    exact Or.inr m
  clock := by
    change 2*(P.path.len+1+(A.hi (i+1)-A.lo (i+1))+1) = _
    have := P.clock
    have := A.count (i+1) (by omega) (by omega)
    omega

end Partial

def build : (n : ℕ) → (n : ℤ) ≤ A.last → A.Partial n
  | 0, _ => A.first
  | n+1, h => (build n (by omega)).more (by omega) (by omega)

def all : A.Partial A.last :=
  (Int.toNat_of_nonneg A.valid) ▸ A.build A.last.toNat (by have := A.valid; omega)

end TriAPX.Raster
