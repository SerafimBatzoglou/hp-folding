module

public import SquareFold.Isolation
public import SquareFold.DirectedBridge

/-! A common statement of the remaining drawing bounds on two
specified selections of sites. The counts, incidence matrix and
directed credits are computed from the two selections. -/
@[expose] public section
namespace SquareFold.Units
open SquareHP Large Middle
variable {w : Word} {s t : Finset (Idx w)} {v : ℤ}

def K (s t : Finset (Idx w)) (v : ℤ) :=
  2*((edges s t).card:ℤ) -
    ((s.card:ℤ)*t.card + 2*(units s:ℤ)*units t - (2*v+1)*(units s+(units t:ℤ)))

def cost (s t : Finset (Idx w)) (rev : Bool) := (matrix (X rev s) (Y rev t)).credit

def Flag (s t : Finset (Idx w)) (v : ℤ) :=
  Middle.flags s.card t.card (2*v+1) (units t) (units s) (edges s t).card

/-- xs and ys can be the positive isolated counts of the parity runs.
The unmarked comparison here has dropped the nonnegative adjustment. -/
structure Products (s t : Finset (Idx w)) (v : ℤ) where
  xs : List ℕ
  ys : List ℕ
  totalX : (isolated s t).card ≤ xs.sum
  totalY : (isolated t s).card ≤ ys.sum
  insert : 2*(runPairs xs ys : ℤ)+2*(xs.length : ℤ)*ys.length ≤ K s t v
  marked : ∀ rev, cost s t rev + 2*(runPairs xs ys : ℤ)-(xs.length : ℤ)*ys.length ≤ K s t v
  centers : Middle.v t.card (2*v+1) (units t) (units s) ≤
    4*min ((edges s t).card:ℤ) (t.card:ℤ)

namespace Products
variable {m : ℤ}

def ledger (h : Products s t v) (ord : units t ≤ units s)
    (ms : m ≤ s.card) (mt : m ≤ t.card) : Ledger m s.card t.card v where
  a := units s
  b := units t
  u := (edges s t).card
  p := min ((edges s t).card:ℤ) (t.card:ℤ)
  q₁ := (marks (X false s) (Y false t)).card
  q₂ := (marks (X true s) (Y true t)).card
  G₁ := cost s t false
  G₂ := cost s t true
  xs := h.xs
  ys := h.ys
  delta := 0
  charge := 2*(2*(units s:ℤ)*(t.card+2*(units t:ℤ))-4*(units t:ℤ)^2)
  cover := by have := (limits t).1; omega
  order := by omega
  edges := by omega
  incident := min_le_left _ _
  marked := by have := edge_count s t; omega
  forward := reading _ _ le_rfl
  reverse := reading _ _ le_rfl
  isolatedX := by
    have := isolated_bound s t
    have := h.totalX
    omega
  isolatedY := by
    have := isolated_bound t s
    have := edges_symm s t
    have := h.totalY
    omega
  adjustment := le_rfl
  inserts := by rw [add_zero]; exact h.insert
  markedInserts₁ := h.marked false
  markedInserts₂ := h.marked true
  align := le_rfl
  split := by
    have d := h.centers
    unfold Middle.v at d
    linarith only [d]

def directed (h : Products s t v) (ord : units t ≤ units s)
    (ms : m ≤ s.card) (mt : m ≤ t.card) (flag : Flag s t v) :
    DirectedLedger m s.card t.card v where
  toLedger := h.ledger ord ms mt
  incidence := min_le_right _ _
  flag := flag
  one := matrix (X false s) (Y false t)
  two := matrix (X true s) (Y true t)
  firstBound := le_rfl
  secondBound := le_rfl

end Products
end SquareFold.Units
