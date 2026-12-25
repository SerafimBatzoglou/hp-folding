module

public import HP3D.StripBurstFunds

/-! Correctness interface for a vector of eligible successor payments at a single physical row. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Burst.Lane
open HP3D.Wide

/-- A nonzero tariff is permitted only for a legal join to the opposite side.
It includes 524288, with the remaining offset supplied by the deposit. -/
def Permitted (s b : Shape) (p q x : Bool) (j v : ℕ) :=
  v=0 ∨ (p=(!q) ∧ s.field j ≠ 255 ∧ (128 ≤ s.field j → x=true) ∧
    v ≤ 524288 + 200*(b.base+s.field j%128))

structure Rate (t : Bool → List Shape) (s : Shape) (p x : Bool) (v : ℕ) : Prop where
  safe : Safe 20 350 v
  cap : ∀ i<350, digit 20 v i ≤ 600000
  agrees : ∀ q j b, j<175 → (t q)[j]?=some b →
    Permitted s b p q x j (digit 20 v (col q j))

def supplement (r d : ℤ) := (r - d + 262144).toNat
def reward (v : ℕ) (r d : ℤ) := v + fill 20 350 (supplement r d)

variable {t : Bool → List Shape} {s b : Shape} {p q x y z : Bool} {j k v : ℕ} {r d f : ℤ}

theorem supplement_lt (l : Range r) (h : -1200 ≤ d) : supplement r d < bias 20 := by
  change _ < 1048576
  unfold Range at l
  unfold supplement
  omega

theorem reward_eq (a : Safe 20 350 v) (l : Range r) (h : -1200 ≤ d) (e : j<350) :
    digit 20 (reward v r d) j = digit 20 v j + supplement r d := by
  have u := supplement_lt l h
  rw [reward,(adding a (filled _ u)).2 _ e,filling e (u.trans (small _).2.1)]

theorem Rate.bounded (a : Rate t s p x v) (l : Range r) (h : -1200 ≤ d) :
    Safe 20 350 (reward v r d) := by
  refine ⟨(adding a.safe (filled _ (supplement_lt l h))).1,?_⟩
  intro i e
  rw [reward_eq a.safe l h e]
  have := a.cap i e
  change _ < 1048576
  unfold Range at l
  unfold supplement
  omega

theorem permits_payment (a : Permitted s b p q x j v) (l : Range r)
    (h : -1200 ≤ d) (m : d ≤ 800) (e : Claims (v+supplement r d) 0 f) :
    p=(!q) ∧ s.field j ≠ 255 ∧ (128 ≤ s.field j → x=true) ∧
      f+d ≤ r + 200*((b.base:ℤ)+s.field j%128) := by
  unfold Range at l
  unfold Claims supplement at e
  rcases a with g|⟨g,i,c,u⟩
  · omega
  exact ⟨g,i,c,by omega⟩

end Burst.Lane

end Detour.Library
end HP3D.Profile.Runs.Strip
