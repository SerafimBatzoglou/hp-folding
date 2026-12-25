module

public import SquareFold.MixedRight

/-! Alternate blocks of opposite orientations, in one lifted
period. A route is an arithmetic certificate for an actual list. -/
@[expose] public section
namespace SquareFold.Mixed
open SquareHP
open Sites (Board)

inductive Route (X Y : ℕ → ℕ) : Bool → ℕ → ℕ → ℕ → Prop
  | done {d i j} : Route X Y d i j 0
  | left {i l r j k s} (il : i < l) (lr : l ≤ r) (rj : r ≤ j)
      (length : j+1 = r+k) (supply : Y i+k ≤ X l)
      (next : Route X Y false l r s) : Route X Y true i j (k+s)
  | right {i l r j k s} (il : i ≤ l) (lr : l ≤ r) (rj : r < j)
      (length : l+1 = i+k) (supply : Y r+k ≤ X j)
      (next : Route X Y true l r s) : Route X Y false i j (k+s)

def NoRoutes (X Y : ℕ → ℕ) (n k : ℕ) :=
  ∀ i, i < n → ∀ d, ¬ Route X Y d i (i+n) k

variable {w : Word} {b : Board w} {S : Finset ℤ} {x v : ℕ → ℤ}
  {f : ℕ → Bool} {a n i j k : ℕ} {d : Bool} {W : ℤ}

theorem Rows.strip (p : Rows b S a n x v f)
    (h : Route p.X p.Y d i j k) (span : j ≤ i+n) :
    Strip b S v f d i j k := by
  induction h with
  | done => exact Strip.zero
  | left il lr rj len space _ ih =>
    exact p.prepend_left il lr rj span len space (ih (by omega))
  | right il lr rj len space _ ih =>
    exact p.prepend_right il lr rj span len space (ih (by omega))

theorem Rows.no_routes (p : Rows b S a n x v f) (low : Low b W)
    (len : k ≤ 16) (charge : 2*W + S.card ≤ 4*(k:ℤ)) :
    NoRoutes p.X p.Y n k := by
  intro i _ d h
  exact charge.not_gt ((p.strip h le_rfl).bill low len)

end SquareFold.Mixed
