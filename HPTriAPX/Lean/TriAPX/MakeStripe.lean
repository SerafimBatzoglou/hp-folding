module
public import TriAPX.RowInsert

/-! Obtain a decoder stripe and its short-row specialization for
the actual host. The contacts need not be at any fixed offset. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions.Lane
open RowClock
variable {P : Dimensions} {I : P.anchors.Insert} {C : P.D.Catalog}
    {r : Lane P} {U : I.Disks C} {n : ℕ} {x : Fin n → C.Id}

theorem rowSizes (r : Lane P) :
    RowScale P.E P.R P.M P.m P.T P.q P.cells (P.lift r.i) P.D.error :=
  P.timing (r.valid.2.trans (Nat.le_succ _))

theorem portWidth (P : Dimensions) : 0 ≤ 2*P.port ∧ 2*P.port ≤ P.D.error := by
  have := P.terminal
  omega

namespace Schedule
variable (h : r.Schedule U x)
include h

theorem length {a b : Idx U.valid.host.word}
    (ha : a ∈ block U.valid.host.word ((U.wall false).copy (r.ix false)))
    (hb : b ∈ block U.valid.host.word ((U.wall true).copy (r.ix true))) :
    nominalTime (items U x) (2*P.port) a b ≤
      r.x true-r.x false + 2*P.M + r.budget*P.M +
        overhead P.q P.T P.cells (P.lift r.i) P.D.error := by
  obtain ⟨la,ca⟩ := r.before U ha
  obtain ⟨lb,cb⟩ := r.after U hb
  rw [h.balance.exactTotal la lb]
  have index : (r.i : ℤ) ≤ P.q := Int.ofNat_le.mpr r.valid.2
  have small : r.budget ≤ 4 := by have := r.allowed; omega
  exact r.rowSizes.total (by have := P.frame; omega) index r.feet.1 r.feet.2 ca cb small 0

theorem bounds {a b : Idx U.valid.host.word}
    (ha : a ∈ block U.valid.host.word ((U.wall false).copy (r.ix false)))
    (hb : b ∈ block U.valid.host.word ((U.wall true).copy (r.ix true))) :
    nominalTime (items U x) (2*P.port) a b ≤
      (U.wall true).x (r.ix true) - (U.wall false).x (r.ix false) + 6*P.M +
        overhead P.q P.T P.cells (P.lift r.i) P.D.error := by
  change _ ≤ P.R/2+r.x true-(P.R/2+r.x false)+6*P.M+_
  rw [add_sub_add_left_eq_sub]
  have g := h.length ha hb
  have := P.room
  rcases r.allowed with t | t <;> rw [t] at g <;> omega

variable (F : U.FloorData P.n P.M P.m P.T P.q)

def stripe : Stripe F.plan where
  ix := r.ix true
  iy := r.ix false
  ixLt := (r.range true).2
  iyLt := (r.range false).2
  n := n
  item := items U x
  sized i := by
    have s := U.allDisks.sized (x i).1 (x i).2
    rw [h.small] at s
    exact s
  order := h.balance.order
  inside b hb a ha i := by
    rw [min_comm,max_comm]
    exact h.balance.inside (r.before U ha).1 (r.after U hb).1 i
  zone i := F.zone (x i)
  cells := P.cells
  lift := P.lift r.i
  width := 2*P.port
  sizes := r.rowSizes
  localWidth := portWidth P
  count := h.count
  length _ hb _ ha := h.bounds ha hb

theorem short (zero : r.budget = 0) : (h.stripe F).Short := by
  intro b hb a ha
  have t := h.length ha hb
  rw [zero,zero_mul,add_zero] at t
  change nominalTime (items U x) (2*P.port) a b ≤
    P.R/2+r.x true-(P.R/2+r.x false)+2*P.M+overhead P.q P.T P.cells (P.lift r.i) P.D.error
  rw [add_sub_add_left_eq_sub]
  exact t

end Schedule
end TriAPX.Patch.Dimensions.Lane
