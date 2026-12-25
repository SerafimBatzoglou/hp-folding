module
public import TriAPX.TurnContact

/-! Trace the connecting paths of a spine as well as its numbered pieces.
The proof uses the actual construction of each prefix. -/
@[expose] public section
namespace TriAPX.Spine
variable {n i j : ℕ} (S : Spine n)

def between (j : ℕ) (h : j+1 < n) :=
  S.clock j (by omega) + (S.piece j (by omega)).len

theorem cutRoom (h : j+1 < n) {t : ℤ} (r : t ≤ (S.cut (j+1) (by omega) h).len) :
    S.between j h+t ≤ S.clock (j+1) h := by
  rw [clock,between]
  exact add_le_add le_rfl r

theorem traceCut (h : j+1 < n) {t : ℤ} (l : 0 ≤ t) (r : t ≤ (S.cut (j+1) (by omega) h).len)
    (v : i < n) (k : j+1 ≤ i) :
    (S.build i v).path.atTime (S.between j h + t) =
      (S.cut (j+1) (by omega) h).atTime t := by
  induction i with
  | zero => omega
  | succ i ih =>
    let p := S.build i (by omega)
    have e : (S.build (i+1) v).path =
        (p.extended v).append _ (p.after v) := rfl
    rw [e]
    have a : S.between j h + t ≤ (p.extended v).len := by
      rw [p.extent]
      refine (S.cutRoom h r).trans ?_
      rcases eq_or_lt_of_le k with g|g
      · obtain rfl := Nat.succ.inj g; exact le_rfl
      exact (le_add_of_nonneg_right (S.piece (j+1) h).nonneg).trans (S.order h v g)
    rw [Route.earlier _ _ _ a,Part.extended]
    rcases eq_or_lt_of_le (show j ≤ i by omega) with g|g
    · subst j
      have w : S.between i h = p.path.len := p.len.symm
      rw [w,Route.later _ _ _ l]
    have b := p.room h (show j+1 ≤ i from g) (S.piece (j+1) h).nonneg
    rw [add_zero] at b
    rw [Route.earlier _ _ _ ((S.cutRoom h r).trans b)]
    exact ih (by omega) g

end TriAPX.Spine
