module

public import SquareFold.PriorLayout
public import SquareFold.DirectedHistory

/-! Restore the site just before the X center of a double. The
incoming head moves back two but the final sites do not move. Hence
the old nested lists still work, with a separate outer overlap test. -/
@[expose] public section
namespace SquareFold.Prior
open SquareHP Alignment Alignment.Match
open SquareFold.Directed (Marks extraL extraR lastL)
open Sites (Board)

abbrev Gains := Offer → ℤ

def useX (g : Gains) (m : Offer) := decide (0 < g m)
def back (g : Gains) (m : Offer) : ℤ := if useX g m then 2 else 0
def backL (g : Gains) (m : Offer) : ℤ := if m.centerLeft then back g m else 0
def backR (g : Gains) (m : Offer) : ℤ := if m.centerLeft then 0 else back g m
def tailL (g : Gains) (m : Offer) := backL g m + extraL m
def tailR (g : Gains) (m : Offer) := backR g m + extraR m
def firstL (g : Gains) (m : Offer) := left m - backL g m
def firstR (g : Gains) (m : Offer) := right m - backR g m

def outside (n : ℤ) (g : Gains) (m : Offer) := outer n m - back g m
def full (g : Gains) (m : Offer) := m.charge + g m
def touches (g : Gains) (m : Offer) :=
  incidence m.center m.tip m.singleton +
    if useX g m then incidence (m.center-2) m.tip m.singleton else 0
def net (g : Gains) (m : Offer) := full g m - 2*touches g m

structure Price (n : ℤ) (g : Gains) (m : Offer) : Prop where
  margin : -n+5 ≤ m.center-back g m+front m
  high : m.center + m.tip ≤ n-5
  odd : (m.center + m.tip)%2 = 1
  start : m.charge ≤ startPrice m
  bonus : g m ≤ if m.singleton then 1 else 2

structure Placed {w : Word} (b : Board w) (g : Gains) (m : Offer) : Prop extends Price b.n g m where
  marks : Marks b m
  earlier : 0 < g m → b.hit (if m.centerLeft then m.center-2 else -(m.center-2))

structure Follows (n : ℤ) (g : Gains) (x y : Offer) : Prop where
  entry : Entry n x y
  free : 0 < g y → 3 ≤ entryX n x y
  prior : 0 < g y → (y.singleton = true ∨ 1 < g y) →
    x.centerLeft = y.centerLeft ∧ x.singleton = false

variable {w : Word} {b : Board w} {n : ℤ} {g : Gains} {m x y : Offer}

theorem widths (g : Gains) (m : Offer) :
    (tailL g m = 0 ∨ tailL g m = 2) ∧ (tailR g m = 0 ∨ tailR g m = 2) := by
  unfold tailL tailR backL backR extraL extraR back width
  split_ifs <;> simp

theorem sides (g : Gains) (m : Offer) : backL g m + backR g m = back g m ∧
    tailL g m + tailR g m = back g m + width m := by
  have := Directed.extras m
  unfold tailL tailR backL backR
  split <;> omega

theorem endpoints (g : Gains) (m : Offer) :
    firstL g m + tailL g m = lastL m ∧ firstR g m + tailR g m = right m + extraR m := by
  unfold firstL firstR tailL tailR lastL
  omega

theorem Placed.starts (h : Placed b g m) :
    b.hit (firstL g m) ∧ b.hit (-(firstR g m)) := by
  have p := h.marks.firstL
  have q := h.marks.firstR
  by_cases pos : 0 < g m
  · have r := h.earlier pos
    cases e : m.centerLeft <;>
      simp [firstL,firstR,backL,backR,back,useX,left,right,e,pos] at p q r ⊢ <;>
      exact ⟨by assumption,by assumption⟩
  simpa [firstL,firstR,backL,backR,back,useX,pos] using And.intro p q

theorem right_site (b : Board w) (g : Gains) (m : Offer) (i : ℤ) :
    b.after (firstL g m) (span b.n m + back g m-i) = b.hit (-(firstR g m+i)) := by
  have := (sides g m).1
  have a := Directed.right_hit b m (i-backR g m)
  unfold Board.after at a ⊢
  rw [firstL,firstR,show left m-backL g m+(span b.n m+back g m-i) =
    left m+(span b.n m-(i-backR g m)) by omega,
    show right m-backR g m+i = right m+(i-backR g m) by omega]
  exact a

end SquareFold.Prior
