module

public import FccHP.Slopes

/-! An aligned pair has two intervening white levels throughout the
overlap. A one-step change in the gap cannot jump past a forbidden
black site. Coordinates are measured in the first face's grid. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {x y d v p q : Site}
  {h g : ℤ → ℤ} {n m : ℕ} {r j i z t k : ℤ}

structure Facing (f : Fold w) (x y d v p q : Site) (n m : ℕ)
    (h g : ℤ → ℤ) (r j i : ℤ) : Prop where
  lower : f.Crest x d v p q n h
  upper : f.Crest y (-d) (-v) (-p) (-q) m g
  meet : Contact x y d v p r j i
  room : 4 ≤ n
  wide : 4 ≤ m

namespace Facing
variable (a : f.Facing x y d v p q n m h g r j i)

def gap (g h : ℤ → ℤ) (r i z : ℤ) := i-g (r-z)-h z

include a in
theorem shift (z k b : ℤ) : grid y (-d) (-v) (-p) (r-z) (j-k) b =
    grid x d v p z k (i-b) := by
  rw [a.meet.place]
  simp only [grid,zsmul_neg,sub_zsmul]
  abel

include a in
theorem upper_site (mz : Small m (r-z)) (mk : Small m (j-k)) :
    f.Exit (-d) (grid x d v p z k (i-g (r-z))) ∧
      f.Clear (grid x d v p z k (i-g (r-z))+ -d) := by
  have h' := a.upper.side _ _ mz mk
  rw [a.shift] at h'
  exact h'

include a in
theorem step (z : ℤ) : gap g h r i z - 1 ≤ gap g h r i (z+1) ∧
    gap g h r i (z+1) ≤ gap g h r i z + 1 := by
  have l := a.lower.slope z
  have u := a.upper.slope (r-(z+1))
  rw [show r-(z+1)+1 = r-z by omega] at u
  unfold gap
  omega

include a in
theorem positive (lo : Small n z) (up : Small m (r-z)) (pos : 0 < gap g h r i z) :
    3 ≤ gap g h r i z := by
  have col := a.meet.col
  have room := a.wide
  have black := (a.upper_site up (k := 0) (by unfold Small; omega)).1.1
  unfold gap at pos ⊢
  have := a.lower.separation lo (by unfold Small; omega) black (by omega)
  omega

include a in
theorem order (lo : Small n z) (up : Small m (r-z)) : 3 ≤ gap g h r i z := by
  have room := a.room
  have near := a.meet.row
  have start : 3 ≤ gap g h r i r := by
    rw [gap,sub_self,a.upper.zero,sub_zero,a.meet.initial a.lower]
  unfold Small at lo up
  have walk (b : ℕ) (u : ℤ) (dist : r-b ≤ u ∧ u ≤ r+b)
      (l : Small n u) (h' : Small m (r-u)) : 3 ≤ gap g h r i u := by
    induction b generalizing u with
    | zero =>
      rw [show u = r by omega]
      exact start
    | succ b ih =>
      apply a.positive l h'
      unfold Small at l h'
      rcases lt_trichotomy u r with lt|eq|gt
      · have prev := ih (u+1) (by omega) (by unfold Small; omega) (by unfold Small; omega)
        have := a.step u
        omega
      · rw [eq]; omega
      · have prev := ih (u-1) (by omega) (by unfold Small; omega) (by unfold Small; omega)
        have v' := a.step (u-1)
        rw [sub_add_cancel] at v'
        omega
  exact walk m z (by omega) lo up

include a in
theorem empty_between (lo : Small n z) (up : Small m (r-z))
    (left : Small n k) (right : Small m (j-k)) (short : gap g h r i z ≤ 5)
    (above : h z < t) (below : t < i-g (r-z)) :
    grid x d v p z k t ∉ f.black := by
  intro black
  have low := a.lower.separation lo left black above
  have hi : grid y (-d) (-v) (-p) (r-z) (j-k) (i-t) ∈ f.black := by
    rw [a.shift,show i-(i-t) = t by omega]
    exact black
  have high := a.upper.separation up right hi (by omega)
  unfold gap at short
  omega

end Facing
end FccHP.Fold
