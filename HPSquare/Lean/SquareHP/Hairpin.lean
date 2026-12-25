module

public import SquareHP.Bundle

/-! A west-to-east return on the left or an east-to-west return
    on the right. The cost differs by four per successive lane. -/
@[expose] public section
namespace SquareHP.Draw

def leftTurn (x c y z : ℤ) (r : ℕ) (p : Site) :=
  let e := (r:ℤ)-2
  (horiz (c-e) x (y-e) p ∨ vert (c-e) (y-e) (z+e) p) ∨ horiz (c-e) x (z+e) p

def rightTurn (x c y z : ℤ) (r : ℕ) (p : Site) :=
  let e := (r:ℤ)-2
  (horiz x (c-e) (y+e) p ∨ vert (c-e) (y+e) (z-e) p) ∨ horiz x (c-e) (z-e) p

def leftCost (x c y z : ℤ) (r : ℕ) := (2*(x-c)+(z-y)+4*((r:ℤ)-2)).toNat
def rightCost (x c y z : ℤ) (r : ℕ) := (2*(c-x)+(z-y)-4*((r:ℤ)-2)).toNat

variable {x c y z : ℤ} {r : ℕ} {p : Site}

theorem left_return (w : c+10 < x) (h : y+10 < z) :
    Bundle (westPort x y) (eastPort x z) (leftCost x c y z) (leftTurn x c y z) := by
  constructor
  · intro r i
    let e := (r:ℤ)-2
    have u : -2 ≤ e ∧ e ≤ 2 := by unfold e; omega
    have l := (Run.eastward (y-e) (show c-e ≤ x by omega)).reverse
    have v := Run.upward (c-e) (show y-e ≤ z+e by omega)
    have a := Run.eastward (z+e) (show c-e ≤ x by omega)
    have m := l.connect v (by simp only [horiz,vert,Prod.ext_iff]; intros; omega)
    have k := m.connect a (by simp only [horiz,vert,Prod.ext_iff]; intros; omega)
    rw [show leftCost x c y z r =
      (x-(c-e)).toNat+(z+e-(y-e)).toNat+(x-(c-e)).toNat by unfold leftCost e; omega]
    exact k
  intro r i s j p f g
  simp only [leftTurn,horiz,vert] at f g
  omega

theorem right_return (w : x+10 < c) (h : y+10 < z) :
    Bundle (eastPort x y) (westPort x z) (rightCost x c y z) (rightTurn x c y z) := by
  constructor
  · intro r i
    let e := (r:ℤ)-2
    have u : -2 ≤ e ∧ e ≤ 2 := by unfold e; omega
    have l := Run.eastward (y+e) (show x ≤ c-e by omega)
    have v := Run.upward (c-e) (show y+e ≤ z-e by omega)
    have a := (Run.eastward (z-e) (show x ≤ c-e by omega)).reverse
    have m := l.connect v (by simp only [horiz,vert,Prod.ext_iff]; intros; omega)
    have k := m.connect a (by simp only [horiz,vert,Prod.ext_iff]; intros; omega)
    rw [show rightCost x c y z r =
      (c-e-x).toNat+(z-e-(y+e)).toNat+(c-e-x).toNat by unfold rightCost e; omega]
    exact k
  intro r i s j p f g
  simp only [rightTurn,horiz,vert] at f g
  omega

theorem left_room (w : c+10 < x) (h : y+10 < z) (i : r ≤ 4) (m : leftTurn x c y z r p) :
    c-2 ≤ p.1 ∧ p.1 ≤ x ∧ y-2 ≤ p.2 ∧ p.2 ≤ z+2 ∧
      (p.1 = x → p = westPort x y r ∨ p = eastPort x z r) := by
  simp only [leftTurn,horiz,vert] at m
  simp only [westPort,eastPort,Prod.ext_iff]
  omega

theorem right_room (w : x+10 < c) (h : y+10 < z) (i : r ≤ 4) (m : rightTurn x c y z r p) :
    x ≤ p.1 ∧ p.1 ≤ c+2 ∧ y-2 ≤ p.2 ∧ p.2 ≤ z+2 ∧
      (p.1 = x → p = eastPort x y r ∨ p = westPort x z r) := by
  simp only [rightTurn,horiz,vert] at m
  simp only [westPort,eastPort,Prod.ext_iff]
  omega

end SquareHP.Draw
