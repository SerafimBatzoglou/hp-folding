module

public import HP3D.Rates

/-! Break each phase into 64 proofs to limit peak memory. -/
@[expose] public section
namespace HP3D.Lower.Menu
open HP3D.Check

def batch (d : Pages) (r : Rate) (p : Bool) (n : ℕ) :=
  every 16 fun k => decide (∀ i : Tile, test d r p i (16*n+k) = true)

def phase (d : Pages) (r : Rate) (p : Bool) := every 64 (batch d r p)

theorem rates {d : Pages} {r : Rate} (h : Small r)
    (lo : phase d r false) (hi : phase d r true) : Wins d r := by
  apply wins h
  intro p i x hx
  have t : phase d r p := by cases p; exact lo; exact hi
  have v := (every_spec ..).mp t (x/16) (by omega)
  have u := (every_spec ..).mp v (x%16) (by omega)
  have g := of_decide_eq_true u i
  rwa [Nat.div_add_mod] at g

end HP3D.Lower.Menu
