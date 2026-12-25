module

public import FccHP.Cut

/-! Throughs preserve order. Between two successive throughs the
number of deleted pairs agrees exactly, also for a skew contact. -/
@[expose] public section
namespace FccHP.Fold.Cut
variable {w : Word} {f : Fold w} {q k M R T : ℕ} {L : Alphabet q k M}
  {x y d v p a : Site} {l u i j r s : ℤ} (c : f.Cut L R T x y d v p a l u)
include c

theorem order (hi : l ≤ i ∧ i ≤ u) (hj : l ≤ j ∧ j ≤ u) (hr : l ≤ r ∧ r ≤ u)
    (hs : l ≤ s ∧ s ≤ u) (first : f.Through x y v i r) (last : f.Through x y v j s)
    (lt : i < j) : r < s :=
  Projected.order c.frame.axis (c.project hi.1 hi.2 hr.1 hr.2 first)
    (c.project hj.1 hj.2 hs.1 hs.2 last) lt

theorem gap (hi : l ≤ i ∧ i ≤ u) (hj : l ≤ j ∧ j ≤ u) (hr : l ≤ r ∧ r ≤ u)
    (hs : l ≤ s ∧ s ≤ u) (first : f.Through x y v i r) (last : f.Through x y v j s)
    (lt : i < j) (no : ∀ b e, i < b → b < j → r < e → e < s → ¬f.Through x y v b e) :
    f.Tiled x v i j := by
  have left := c.project hi.1 hi.2 hr.1 hr.2 first
  have right := c.project hj.1 hj.2 hs.1 hs.2 last
  apply tile c.frame.axis lt
  · intro turn
    exact c.disjoint (i := i+1) (by omega) (by omega) hr.1 hr.2 (PPBond.unique turn first)
  · intro turn
    unfold TurnAt at turn
    rw [sub_add_cancel] at turn
    exact c.disjoint (i := j-1) (by omega) (by omega) hs.1 hs.2 (turn.symm.unique last)
  · intro b lo up
    rcases c.step (i := b) (by omega) (by omega) with turn|⟨e,across⟩
    · exact turn
    · exact (no b e lo up (Projected.order c.frame.axis left across lo)
        (Projected.order c.frame.axis across right up) across.1).elim

theorem count (hi : l ≤ i ∧ i ≤ u) (hj : l ≤ j ∧ j ≤ u) (hr : l ≤ r ∧ r ≤ u)
    (hs : l ≤ s ∧ s ≤ u) (first : f.Through x y v i r) (last : f.Through x y v j s)
    (lt : i < j) (no : ∀ b e, i < b → b < j → r < e → e < s → ¬f.Through x y v b e) :
    ∃ n : ℕ, j-i = 2*n+1 ∧ s-r = 2*n+1 ∧ f.Tiled x v i j ∧ f.Tiled y v r s := by
  have lt' := c.order hi hj hr hs first last lt
  have lower := c.gap hi hj hr hs first last lt no
  have upper := c.rev.gap hr hs hi hj first.rev last.rev lt' (by
    intro e b h g h' g' through
    exact no b e h' g' h g through.rev)
  have := lower.1
  have := upper.1
  have := (c.project hi.1 hi.2 hr.1 hr.2 first).2
  have := (c.project hj.1 hj.2 hs.1 hs.2 last).2
  exact ⟨(j-i).toNat/2,by omega,by omega,lower,upper⟩

end FccHP.Fold.Cut
