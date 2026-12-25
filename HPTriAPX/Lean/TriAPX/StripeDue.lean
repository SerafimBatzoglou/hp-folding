module
public import TriAPX.MakeStripe

/-! Word-level entry times for the decoder, in both reading directions.
Tests at a column are attached to their nominal zero-phase cell. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions.Lane
open RowClock Finset
variable {P : Dimensions} {I : P.anchors.Insert} {C : P.D.Catalog}
    {r : Lane P} {U : I.Disks C} {n : ℕ} {x : Fin n → C.Id}

def AtCell (r : Lane P) (U : I.Disks C) (x : Fin n → C.Id) (i : Fin n) (j : ℤ) :=
  r.start U (x i)-r.L I = r.cell j + ∑ t ∈ prior r.forward i, excess P (x t)

namespace Schedule
variable (h : r.Schedule U x)
include h

theorem entry {a b : Idx U.valid.host.word}
    (ha : a ∈ block U.valid.host.word ((U.wall false).copy (r.ix false)))
    (hb : b ∈ block U.valid.host.word ((U.wall true).copy (r.ix true)))
    {i : Fin n} {j : ℤ} (atCell : r.AtCell U x i j) :
    nominalTime (items U x) (2*P.port) a (first (items U x) (decide (a < b)) i) =
      r.L I-stamp r.forward U.anchors.zero a + r.cell j := by
  apply h.balance.exactEntry (r.before U ha).1 (r.after U hb).1
  simp only [correction]
  rw [show enter r.forward U.anchors.zero (items U x i) = r.start U (x i) from
    (intervals r U (x i)).1]
  exact atCell

variable (F : U.FloorData P.n P.M P.m P.T P.q)

theorem due {i : Fin n} {j c u : ℤ} (atCell : r.AtCell U x i j)
    (valid : 1 ≤ j ∧ j ≤ P.cells) (target : 100000*(j*P.step-c) = u) :
    (h.stripe F).Due i (P.R/2+c) u := by
  intro b hb a ha
  have t := h.entry ha hb atCell
  have eq : (h.stripe F).entry b a i = first (items U x) (decide (a < b)) i := by
    simp only [Stripe.entry,first,decide_eq_true_eq]
    rfl
  rw [eq]
  change |100000*(nominalTime (items U x) (2*P.port) a _ -
    (P.R/2+c-(P.R/2+r.x false)) - 2*P.M)-u| ≤
    100000*overhead P.q P.T P.cells (P.lift r.i) P.D.error
  rw [t,add_sub_add_left_eq_sub]
  have l := r.before U ha
  have index : 1 ≤ (r.i : ℤ) ∧ (r.i : ℤ) ≤ P.q := by have := r.valid; omega
  have port : 0 ≤ P.port ∧ P.port ≤ P.D.error := by have := P.terminal; omega
  have s := r.rowSizes.entry (by have := P.frame; omega) index r.feet.1
    ⟨(sub_pos.mpr l.1).le,l.2⟩ valid port P.grid.1 target 0
  rw [mul_zero,sub_zero] at s
  unfold cell
  rw [←add_sub_assoc]
  exact s

theorem earlier : P.N ≤ (h.stripe F).ix := (r.range true).1

variable {disk : Fin P.N → C.Id} (G : P.Supply U disk)

def station (i : Fin n) {l c d : Fin P.N} (left : l < c) (right : c < d) :=
  G.station F (h.stripe F) (h.earlier F) i left right

theorem scheduled {i : Fin n} {l c d : Fin P.N} (left : l < c) (right : c < d)
    {j u : ℤ} (atCell : r.AtCell U x i j)
    (valid : 1 ≤ j ∧ j ≤ P.cells) (target : 100000*(j*P.step-P.column c) = u) :
    (h.station F G i left right).Due u :=
  h.due F atCell valid target

end Schedule
end TriAPX.Patch.Dimensions.Lane
