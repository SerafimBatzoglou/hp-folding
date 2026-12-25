module

public import SquareHP.Elapsed

/-! A rail description independent of the encoding. The same nominal
    stations work in either orientation. -/
@[expose] public section
namespace SquareHP.Wall

def atStation (S Z : ℤ) (j : ℕ) :=
  if j = 0 then 500*Z else if j = 1 then 900*Z else if j = 2 then S-900*Z else S-500*Z

def index (r : Bool) (j : ℕ) := if r then 3-j else j

theorem index_lt (r : Bool) {j : ℕ} (h : j < 4) : index r j < 4 := by
  unfold index
  split <;> omega

structure Rail (S Z d l H N : ℤ) (t : ℕ → ℤ) (v : ℤ → Site) : Prop where
  start : Box.dist (v 0) (0,-l) ≤ 23*d
  stop : Box.dist (v N) (S-l,0) ≤ 23*d
  total : S+2*H ≤ N ∧ N ≤ S+2*H+6*d
  speed : ∀ i j, 0 ≤ i → i ≤ j → j ≤ N → Box.dist (v i) (v j) ≤ j-i
  valid : ∀ j, j < 4 → 0 ≤ t j ∧ t j ≤ N
  clock : ∀ j, j < 4 →
    atStation S Z j + H - 6*d ≤ t j ∧ t j ≤ atStation S Z j + H + 6*d

end SquareHP.Wall

namespace SquareHP.Rails.Size.Plan
open Wall
variable (P : Plan) {k j a b : ℕ}

def stopAt (k a b : ℕ) (r : Bool) (j : ℕ) :=
  elapsed r a b (P.originTime k (Wall.index r j))

theorem station_eq (j : ℕ) : P.station j = atStation P.S P.Z j := by
  unfold station atStation
  split_ifs <;> omega

namespace RailClock
variable {P} (C : P.RailClock k a b) (H : P.Scaled) (r : Bool)
include C H

theorem stop_valid (u : j < 4) :
    0 ≤ P.stopAt k a b r j ∧ P.stopAt k a b r j ≤ (b:ℤ)-a := by
  obtain ⟨p,q⟩ := C.bounds H (index_lt r u)
  have h := span r p.le q.le
  exact ⟨h.1,h.2.1⟩

theorem stop_position (f : Fold P.word) (A : Chart) (u : j < 4) :
    route f A r a b (P.stopAt k a b r j) =
      A.map (P.origin f k (Wall.index r j)) := by
  obtain ⟨p,q⟩ := C.bounds H (index_lt r u)
  rw [route,stopAt,(Wall.span r p.le q.le).2.2]
  rfl

theorem stop_time (u : j < 4) :
    Wall.atStation P.S P.Z j + P.liftZ k - 6*P.wallMargin ≤ P.stopAt k a b r j ∧
    P.stopAt k a b r j ≤ Wall.atStation P.S P.Z j + P.liftZ k + 6*P.wallMargin := by
  have z := C.total H
  have v := C.anchor H (index_lt r u)
  rw [← P.station_eq]
  unfold stopAt elapsed
  cases r
  · simp only [Wall.index,Bool.false_eq_true,↓reduceIte] at v ⊢
    omega
  · simp only [Wall.index,↓reduceIte,P.station_rev u] at v ⊢
    omega

end RailClock
end SquareHP.Rails.Size.Plan
