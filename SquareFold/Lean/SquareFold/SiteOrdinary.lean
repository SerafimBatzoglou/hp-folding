module

public import SquareFold.SiteMatch

/-! Chronological steps for ordinary pairs, the first pair and
terminal overlaps, paying the assigned price at the actual sites. -/
@[expose] public section
namespace SquareFold.Sites
open SquareHP Drawing SquareFold.Units
open Drawing.Opening (loss)
open Replay (Event translate dues assigned)

namespace Match
variable {w : Word} {b : Board w} {s t : Finset ℤ} {a c x y u v H : ℤ}
  {p : ℕ} {m : Bool}

theorem first (h : Match b s t a c x y) (m : Bool) (no : ¬ overlap s t a c)
    (op : Cuts.opens (heads s) (reflect (-1) (heads t)) (a,-1-c)) :
    History b m 0 (x+extra s a) (y+extra t c) (assigned m s t a c) := by
  let z := Event.pair (Tag.code s t a) (Tag.code t s c)
  have k := Replay.regular m (m := 3) (by decide) h.left.head h.right.head no
    (fun _ => op) (by intro; omega)
  have := h.caps
  obtain ⟨j,q,eq⟩ := h.outside m
  apply History.first (z := z) (x := x) (y := y) (d := extra s a) (e := extra t c)
    (k := j) ⟨by decide,trivial⟩ h.left.plain_tail h.right.plain_tail
    (h.clear.mpr no) h.far h.odd q
  · intro e
    change (0:ℕ) = 1 at e
    omega
  unfold z
  omega

theorem next (h : Match b s t a c x y) (prev : History b m p u v H)
    (pv : p ≤ 2) (l : b.hit u) (r : b.right v)
    (et : Entry s a x u p) (ft : Entry t c y v p) (no : ¬ overlap s t a c)
    (later : p=0 → ¬ Cuts.opens (heads s) (reflect (-1) (heads t)) (a,-1-c)) :
    History b m 0 (x+extra s a) (y+extra t c) (H+assigned m s t a c) := by
  let i := Tag.code s t a
  let j := Tag.code t s c
  have k := Replay.regular m (m := p) (by omega) h.left.head h.right.head no
    (by intro; omega) later
  rw [Replay.outsideCredit,ite_eq_right (by
    simp only [Bool.and_eq_true,beq_iff_eq]; omega),add_zero] at k
  have := h.caps
  obtain ⟨m₀,a₀,b₀⟩ := full_rule m pv i j
  rw [← m₀]
  apply prev.next (z := .pair i j) (by omega) ⟨by omega,trivial⟩ _ _ (h.clear.mpr no)
  · unfold i j
    have : 0 ≤ loss (b.n-gap x y) := by unfold loss; split <;> omega
    omega
  · rw [a₀]
    exact h.left.full_chain l et m j
  rw [b₀]
  exact h.right.full_chain r ft m i

theorem terminal (h : Match b s t a c x y) (prev : History b true p u v H)
    (pv : p ≤ 2) (l : b.hit u) (r : b.right v)
    (et : Entry s a x u p) (ft : Entry t c y v p) (bad : overlap s t a c) :
    Nonempty (Placement b.sites true (H+assigned true s t a c)) := by
  let i := Tag.code s t a
  let j := Tag.code t s c
  obtain ⟨a₀,b₀⟩ := last_rule pv i j
  have k := Replay.terminal_payment (m := p) bad
  have eq : loss (gap x y) = if a+c= -2 then 2 else 0 := by
    unfold loss
    simp only [h.unit]
  have step : History b true (translate true p (.last i j)).mode x y
      (H+assigned true s t a c) := by
    apply prev.next (z := .last i j) (by omega) ⟨by omega,rfl,by omega⟩ _ _ h.pos
    · unfold i j
      omega
    · rw [a₀]
      exact h.left.last_chain l et
    rw [b₀]
    exact h.right.last_chain r ft
  exact step.place

theorem alone (bad : overlap s t a c) (m : Bool) : assigned m s t a c ≤ 4 := by
  cases m with
  | false => rw [Replay.omitted bad]; decide
  | true =>
    rw [Replay.terminal_payment (m := 3) bad,dues]
    have := (Replay.tag_bound (Tag.code s t a) (Tag.code t s c)).2
    split <;> omega

end Match
end SquareFold.Sites
