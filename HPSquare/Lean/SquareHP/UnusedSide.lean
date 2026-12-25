module

public import SquareHP.ArcValues

/-! If neither hit lies on an open side, the arc misses the whole
    side, including its two corners. -/
@[expose] public section
namespace SquareHP

def wallX (b : Bool) : Site := if b then (1,0) else (-1,0)
def wallY (b : Bool) : Site := if b then (0,1) else (0,-1)
def extreme (b : Bool) (o r : ℤ) := if b then o+r else o-r

theorem free_corner {v w : Site} (u : v ∈ dirs) (t : w ∈ dirs) (ne : v ≠ w) :
    ∃ x y : Bool, -v ≠ wallX x ∧ w ≠ wallX x ∧ -v ≠ wallY y ∧ w ≠ wallY y :=
  (show ∀ i ∈ dirs, ∀ j ∈ dirs, i ≠ j →
    ∃ a b : Bool, -i ≠ wallX a ∧ j ≠ wallX a ∧ -i ≠ wallY b ∧ j ≠ wallY b
    by decide +kernel) v u w t ne

namespace OpenSide
variable {v o p : Site} {r : ℤ} {b : Bool} (a : OpenSide v o p r) (u : v ∈ dirs)
include a u

theorem off_x (ne : v ≠ wallX b) : p.1 ≠ extreme b o.1 r := by
  simp only [dirs,Finset.mem_insert,Finset.mem_singleton] at u
  rcases u with rfl|rfl|rfl|rfl <;> cases b <;>
    simp [OpenSide,advance,Flux.ccw,wallX,extreme] at a ne ⊢ <;> omega

theorem off_y (ne : v ≠ wallY b) : p.2 ≠ extreme b o.2 r := by
  simp only [dirs,Finset.mem_insert,Finset.mem_singleton] at u
  rcases u with rfl|rfl|rfl|rfl <;> cases b <;>
    simp [OpenSide,advance,Flux.ccw,wallY,extreme] at a ne ⊢ <;> omega

end OpenSide

namespace Fold.Crossing
variable {w : Word} {f : Fold w} {o : Site} {r : ℤ} {a b : ℕ} {F : Site → ℤ}
  (C : f.Crossing o r a b F)
include C

theorem untouched {P : Site → Prop} (l : ¬P (f.atTime a)) (h : ¬P (f.atTime b))
    (outside : ∀ x, P x → r ≤ supDist o x) {x y : Site} (touch : P x ∨ P y)
    (t : ℕ) (u : a ≤ t) (z : t < b) : Flux.toll (f.atTime t) (f.atTime (t+1)) x y = 0 := by
  have miss (i : ℕ) (p : a ≤ i) (q : i ≤ b) : ¬ P (f.atTime i) := by
    rcases p.eq_or_lt with e|e
    · rwa [← e]
    rcases q.eq_or_lt with k|k
    · rwa [k]
    exact fun g => (C.inner i e k).not_ge (outside _ g)
  have bad (i j : ℕ) (m : ¬ P (f.atTime i)) (n : ¬ P (f.atTime j)) :
      ¬ (f.atTime i = x ∧ f.atTime j = y) := by
    rintro ⟨rfl,rfl⟩
    exact touch.elim m n
  have p := miss t u z.le
  have q := miss (t+1) (by omega) z
  simp [Flux.toll,bad _ _ p q,bad _ _ q p]

end Fold.Crossing
end SquareHP
