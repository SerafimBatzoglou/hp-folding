module

public import SquareFold.Script

/-! The score guarantee for rank certificates on an actual HP word. -/
@[expose] public section
namespace SquareFold.Circle
open SquareHP Rung

structure Plan (n : ℕ) where
  first : Fin n
  last : Fin n
  head : Move n
  rest : List (Move n)
deriving Repr

namespace Plan
variable {n : ℕ} {w : Word} {s : Finset (Idx w)}

def moves (p : Plan n) := p.head :: p.rest

def accepts (p : Plan n) (g : Fin n → ℕ) : Bool :=
  decide (dist g p.first p.last % 2 = 1) &&
    check (dist g p.first) p.first p.last fresh p.moves

def value (p : Plan n) (g : Fin n → ℕ) :=
  price (dist g p.first) p.first p.last p.moves + Layer.point (dist g p.last p.first)

def length (p : Plan s.card) := dist (gap s) p.first p.last
def cut (p : Plan s.card) := ((index s p.first).val : ℤ)
def labels (p : Plan s.card) := Present s (period w) p.cut

theorem bounds (p : Plan s.card) : 0 ≤ p.cut ∧ p.cut < period w := by
  have := (index s p.first).isLt
  unfold cut period
  omega

theorem initial (p : Plan s.card) :
    AtRung (dist (gap s) p.first) p.first p.last (period w) p.length p.labels := by
  refine ⟨by rw [dist_self,sub_zero]; rfl,?_,?_⟩
  · unfold length
    rw [dist_gap]
    exact (Loop.tick_bounds p.bounds.1 p.bounds.2 (Int.natCast_nonneg _)
      (by have := (index s p.last).isLt; unfold period; omega)).2
  · intro k
    rw [dist_self,sub_zero]
    exact dist_present p.first k

theorem parity (p : Plan s.card) (ok : p.accepts (lower (gap s)) = true) :
    p.length%2=1 ∧ ((period w : ℤ)-p.length)%2=1 := by
  have e := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  have a := (dist_stretch (gap s) p.first p.last).parity
  have b := even_period w
  unfold length
  omega

def schedule (p : Plan s.card) (ok : p.accepts (lower (gap s)) = true) :
    Schedule (period w) p.length p.labels clear
      (price (dist (lower (gap s)) p.first) p.first p.last p.moves) :=
  interpret (r := fresh) (diff_stretch (gap s) p.first) p.initial p.head p.rest
    (Bool.and_eq_true_iff.mp ok).2

theorem room (w : Word) : (w.length : ℤ) ≤ period w := by unfold period; omega

def draw (p : Plan s.card) (ok : p.accepts (lower (gap s)) = true) : Fold w :=
  (p.schedule ok).compile.result w p.cut (room w) p.bounds.1 p.bounds.2
    p.initial.outer (p.parity ok).2 (p.parity ok).1

theorem realizes (p : Plan s.card) (ok : p.accepts (lower (gap s)) = true)
    (sub : s ⊆ hs w) : p.value (lower (gap s)) ≤ (p.draw ok).score := by
  have ne : p.first ≠ p.last := by
    have odd := (p.parity ok).1
    unfold length at odd
    intro eq
    rw [eq,dist_self] at odd
    omega
  have eq : (period w : ℤ)-p.length = dist (gap s) p.last p.first := by
    unfold length
    rw [← period_gap (s := s) (Nat.zero_lt_of_lt p.first.isLt),dist_compl _ ne]
  unfold value
  rw [(dist_stretch (gap s) p.last p.first).price,← eq]
  apply Schedule.realizes s sub (p.schedule ok)
  · simpa only [dist_self,cut] using dist_present p.first p.first
  · exact dist_present p.first p.last

end Plan
end SquareFold.Circle
