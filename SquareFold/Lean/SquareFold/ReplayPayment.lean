module

public import SquareFold.ReplayLabels
public import SquareFold.CapPrice

/-! One-event inequalities in the common coordinates of the cut.
At a return from a reversed block the full two-unit reserve is
available, including when this is the opening base pair. -/
@[expose] public section
namespace SquareFold.Replay
open SquareFold.Units

variable {s t : Finset ℤ} {x y : ℤ}

def assigned (marked : Bool) (s t : Finset ℤ) (x y : ℤ) :=
  basic s t x y + if marked then Bonus.posted s t x y else 0

def outsideCredit (marked : Bool) (m : ℕ) (s t : Finset ℤ) (x y : ℤ) : ℤ :=
  if marked && m == 3 then Bonus.outside s t x y else 0

theorem regular (marked : Bool) {m : ℕ} (mode : m ≤ 3)
    (hx : x ∈ heads s) (hy : y ∈ heads t) (no : ¬ overlap s t x y)
    (first : m = 3 → Cuts.opens (heads s) (reflect (-1) (heads t)) (x,-1-y))
    (later : m = 0 → ¬ Cuts.opens (heads s) (reflect (-1) (heads t)) (x,-1-y)) :
    assigned marked s t x y ≤ dues marked m (.pair (Tag.code s t x) (Tag.code t s y)) +
      outsideCredit marked m s t x y - 2*(capCost s t x y : ℤ) := by
  obtain ⟨a,b⟩ := not_or.mp no
  simp only [assigned,basic,no,↓reduceIte,Bonus.posted,a,b,dues,price_label hx hy,
    outsideCredit]
  cases marked with
  | false => simp
  | true =>
    have := (tag_bound (Tag.code s t x) (Tag.code t s y)).1
    have le : Bonus.outside s t x y ≤ 2 := by unfold Bonus.outside; split <;> omega
    rcases (show m=0 ∨ m=1 ∨ m=2 ∨ m=3 by omega) with rfl|rfl|rfl|rfl
    · simp [crossed,later]; omega
    · simp [crossed]; split <;> omega
    · simp [crossed]; split <;> omega
    simp [crossed,first]; omega

theorem terminal_payment {m : ℕ}
    (h : overlap s t x y) :
    assigned true s t x y =
      dues true m (.last (Tag.code s t x) (Tag.code t s y)) -
        (if x+y = -2 then 2 else 0) := by
  simp only [assigned,basic,h,↓reduceIte,zero_add,Bonus.posted,dues]
  rcases h with a|b
  · simp [a]
  simp [b]

theorem omitted (h : overlap s t x y) : assigned false s t x y = 0 := by
  simp [assigned,basic,h]

end SquareFold.Replay
