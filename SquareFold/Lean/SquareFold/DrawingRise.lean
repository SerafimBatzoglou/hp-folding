module

public import SquareFold.DrawingOffer

/-! Instantiate the vertical pivot. The height-three case clears
the west ray, and clears the east ray only for a short upper arm.
Height five clears both. -/
@[expose] public section
namespace SquareFold.Drawing
open SquareHP Rung
open Rung.Layer (point)

variable {d e R : ℤ} {M : ℤ → Prop}

def lowRise (hd : 4 ≤ d) (he : 2 ≤ e) (ed : d%2=0) (ee : e%2=0) :
    Tile 6 (if e=2 then 3 else 1) d e :=
  pivot (h := 3) (t := (d-2)/2) (by omega) (by omega) (by decide)
    (link e he ee False)
    (by unfold flat; split <;> decide)
    (by unfold east; split <;> omega)

def highRise (hd : 6 ≤ d) (he : 4 ≤ e) (ed : d%2=0) (ee : e%2=0) :
    Tile 6 3 d e :=
  pivot (h := 5) (t := (d-4)/2) (by omega) (by omega) (by decide)
    (tall e 4 (by decide) he ee) (by unfold flat; decide) (fun _ => trivial)

def highSwitch (hd : 3 ≤ d) (he : 5 ≤ e) (ed : d%2=1) (ee : e%2=1) :
    Tile 7 3 d e :=
  let t : Tile 6 3 e d := pivot (h := 4) (t := (e-3)/2)
    (by omega) (by omega) (by decide) (tall d 3 (by decide) hd ed)
    (by unfold flat; decide) (fun _ => trivial)
  t.flip (by unfold valid; decide) (by unfold valid; decide)

theorem rise_route (hd : 4 ≤ d) (he : 2 ≤ e) (ed : d%2=0) (ee : e%2=0)
    (room : d+e < R) (x : M d) (y : M (R-e)) :
    Route 6 (if e=2 ∨ 6 ≤ d then 3 else 1) d e R M (point (R-d-e)) := by
  by_cases big : 6 ≤ d ∧ 4 ≤ e
  · rw [ite_eq_left (Or.inr big.1)]
    exact .basic (highRise big.1 big.2 ed ee) (by unfold valid; decide)
      (by unfold valid; decide) (Or.inl (by omega)) room x y
  rw [show (if e=2 ∨ 6 ≤ d then 3 else 1 : ℕ) = (if e=2 then 3 else 1) by
    split_ifs <;> omega]
  exact .basic (lowRise hd he ed ee) (by unfold valid; decide)
    (by unfold valid; split <;> decide) (Or.inl (by omega)) room x y

end SquareFold.Drawing
