module

public import SquareFold.MixedGrid

/-! With no center between two references, even endpoints included,
at most one blocked center can lie just outside either endpoint.
The interior references are completely clear. -/
@[expose] public section
namespace SquareFold.Mixed
open SquareHP Swing.Arcs.Proof
open Sites (Board)

structure Flat (X Y : ℕ → ℕ) (i e : ℕ) : Prop where
  empty : X (i+e) ≤ Y i
  total : Y (i+e) ≤ X i+2
  before : X (i+e) ≤ X i+1
  after : Y (i+e) ≤ Y i+1
  interior : 2 ≤ e → Y (i+e-1) ≤ X (i+1)

def GapCell (n a k e j g : ℕ) :=
  ∀ {X Y}, Wheel X Y n a → NoRoutes X Y n k → Flat X Y 0 e → Flat X Y j g → False

def Stop (n a k z : ℕ) := GapCell n a k z 0 z

def GapGrid (n a k z : ℕ) :=
  Stop n a k z ∧ ∀ e, e < z → ∀ m, m < n-z → GapCell n a k e (e+1+m) (z-1-e)

variable {w : Word} {b : Board w} {S : Finset ℤ} {x v : ℕ → ℤ}
    {f : ℕ → Bool} {X Y : ℕ → ℕ} {a n i j k e z : ℕ} {W : ℤ}

theorem Flat.seeds (h : Flat X Y i e) (n : ℕ) (ok : decide (i+e < n) = true) :
    Le X Y n (i+n) (i+e) 64 ∧
    Le X Y n i (i+e+n) 66 ∧
    Le X Y n i (i+e) 65 ∧
    Le X Y n (i+n) (i+e+n) 65 ∧
    (if 2 ≤ e then Le X Y n (i+1) (i+e-1+n) 64 else True) := by
  have := of_decide_eq_true ok
  have left (l : ℕ) (a : l < n) : read X Y n l = X l := by simp [Swing.Arcs.Proof.read,a]
  have right (l : ℕ) : read X Y n (l+n) = Y l := by simp [Swing.Arcs.Proof.read]
  obtain ⟨l,r,s,t,u⟩ := h
  unfold Le
  simp only [right,left _ (by omega : i < n),left _ (by omega : i+e < n)]
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  split
  · rw [left _ (by omega)]
    have := u (by omega)
    omega
  trivial

namespace Rows
variable (p : Rows b S a n x v f)

def Clear (x v : ℕ → ℤ) (i j : ℕ) :=
  ∀ r, x r < v i ∨ v j < x r

theorem flat (h : Clear x v i (i+e)) : Flat p.X p.Y i e := by
  let j := i+e
  have lo : v i-2 ≤ x (p.X i) := p.centers.at_cut _
  have hi (r : ℕ) (gt : v i ≤ x r) : v j < x r := (h r).resolve_left gt.not_gt
  have head : v j < x (p.X i+1) := hi _ (by
    have := p.centers.gap (show p.X i < p.X i+1 by omega)
    omega)
  have a := margins (f i)
  have c := margins (f j)
  have t := p.y_le.mp (show p.Y i ≤ p.Y i from le_rfl)
  have y := hi (p.Y i) (by omega)
  constructor
  · exact le_of_not_gt fun q => by have := p.x_lt.mp q; unfold j at y; omega
  · apply p.y_le.mpr
    have := p.centers.gap (show p.X i+1 < p.X i+2 by omega)
    unfold j at *
    omega
  · exact le_of_not_gt fun q => by have := p.x_lt.mp q; unfold j at head; omega
  · apply p.y_le.mpr
    have := p.centers.gap (show p.Y i < p.Y i+1 by omega)
    unfold j at *
    omega
  intro e2
  have xlo : v (i+1)-2 ≤ x (p.X (i+1)) := p.centers.at_cut _
  have := p.partners.gap (show i < i+1 by omega)
  have := hi (p.X (i+1)) (by omega)
  have := p.partners.gap (show i+e-1 < j by unfold j; omega)
  have := margins (f (i+e-1))
  exact p.y_le.mpr (by omega)

end Rows
end SquareFold.Mixed
