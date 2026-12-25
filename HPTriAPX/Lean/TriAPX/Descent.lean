module
public import TriAPX.SweepCount

/-! Append consecutive rows without sharing any vertex. Inductively
track the exact visited sites, the clock and both endpoints. -/
@[expose] public section
namespace TriAPX.Sweep
variable (S : Sweep)

def covers (i : ℤ) (z : Site) :=
  ∃ j, 0 ≤ j ∧ j ≤ i ∧ z.2 = S.r-j ∧ S.first j ≤ z.1 ∧ z.1 ≤ S.hi j

structure Partial (i : ℤ) (u : 0 ≤ i) (v : i < 2*S.r) where
  path : Route
  start : path.start = (S.c,S.r)
  finish : path.finish = (S.row i u v).finish
  sites : ∀ z, path.visits z ↔ S.covers i z
  clock : 2*(path.len+S.c) = S.count (i+1)

def initial (v : 0 < 2*S.r) : S.Partial 0 le_rfl v where
  path := S.row 0 le_rfl v
  start := by rw [S.row_start]; simp [first]
  finish := rfl
  sites z := by
    rw [S.row_sites]
    refine ⟨fun h => ⟨0,le_rfl,le_rfl,h⟩,?_⟩
    rintro ⟨j,a,b,e⟩
    obtain rfl := le_antisymm b a
    exact e
  clock := S.initial_count v

namespace Partial
variable {S} {i : ℤ} {u : 0 ≤ i} {v : i < 2*S.r} (P : S.Partial i u v)
    (t : i+1 < 2*S.r)

theorem follows : P.path.Follows (S.row (i+1) (by omega) t) := by
  constructor
  · rw [P.finish]
    exact S.descent u t
  intro z x y
  obtain ⟨_,_,_,_,_⟩ := (P.sites z).mp x
  have := ((S.row_sites _ _).mp y).1
  omega

def more : S.Partial (i+1) (by omega) t where
  path := P.path.connect _ (P.follows t)
  start := by rw [Route.connect_start,P.start]
  finish := Route.connect_finish ..
  sites z := by
    rw [Route.connect_visits,P.sites,S.row_sites]
    constructor
    · rintro (⟨j,l,r,h⟩|h)
      · exact ⟨j,l,by omega,h⟩
      exact ⟨i+1,by omega,le_rfl,h⟩
    rintro ⟨j,l,r,h⟩
    by_cases b : j ≤ i
    · exact Or.inl ⟨j,l,b,h⟩
    obtain rfl := show j = i+1 by omega
    exact Or.inr h
  clock := by
    change 2*(P.path.len+1+(S.row (i+1) (by omega) t).len+S.c) = _
    have := P.clock
    have := S.row_count (show 0 < i+1 by omega) t
    omega

end Partial

def build : (n : ℕ) → (v : (n : ℤ) < 2*S.r) → S.Partial n (by omega) v
  | 0, v => S.initial v
  | n+1, v => (build n (by omega)).more v

def last := 2*S.r-1

theorem last_ok : 0 ≤ S.last ∧ S.last < 2*S.r := by
  have := S.large
  unfold last
  omega

def through (i : ℤ) (u : 0 ≤ i) (v : i < 2*S.r) : S.Partial i u v := by
  generalize eq : i.toNat = n
  have h : i = n := by omega
  subst i
  exact S.build n v

def down : S.Partial S.last S.last_ok.1 S.last_ok.2 :=
  S.through S.last S.last_ok.1 S.last_ok.2

theorem down_finish : S.down.path.finish = (S.lo S.last+1,S.r-S.last) := by
  have := S.large
  rw [S.down.finish,S.row_finish,ite_eq_right (by unfold last; omega)]
  rw [first,ite_eq_right (by unfold last; omega)]

theorem down_length : S.down.path.len = 3*S.r^2-S.c := by
  have t := S.down.clock
  rw [show S.last+1 = 2*S.r by unfold last; omega,S.total_count] at t
  omega

end TriAPX.Sweep
