module
public import TriAPX.GridSites

/-! Apply the grid construction on [0,Z] in every ordinary row. -/
@[expose] public section
namespace TriAPX.Patch
open Dimensions Finset

theorem Dimensions.gridLength (P : Dimensions) :
    (((P.cells.toNat : ℕ) : ℤ)+1)*P.step = P.Z := by
  rw [Int.toNat_of_nonneg P.cellCount.1,P.cellCount.2.2]

theorem Dimensions.gridSize (P : Dimensions) : 0 < Cell.half P ∧ 2*Cell.half P < P.step := by
  have := P.grid
  unfold Cell.half
  omega

namespace Single
variable (A : Single) (a : Assignment A.v) (r : A.P.Lane)

def crossing (j : ℤ) :
    Across (A.P.height r.i) (j*A.P.step-Cell.half A.P) (j*A.P.step+Cell.half A.P) where
  path := A.cross a r j
  start := (A.crossEnds a r j).1
  finish := (A.crossEnds a r j).2
  sites m := by
    obtain ⟨x,_,y⟩ := A.crossSites a m
    have := A.P.grid
    unfold Cell.half at *
    rw [abs_eq_max_neg] at x y
    exact ⟨by omega,by omega,fun _ => y (by omega)⟩

def grid : Grid where
  s := A.P.step
  h := Cell.half A.P
  y := A.P.height r.i
  size := A.P.gridSize
  cell i := A.crossing a r ((i : ℤ)+1)

def strip : Across (A.P.height r.i) 0 A.P.Z :=
  (A.grid a r).total A.P.cells.toNat A.P.Z A.P.gridLength

def fees (n : ℕ) := ∑ i ∈ range n, A.fee a r ((i : ℤ)+1)

theorem elapsed (n : ℕ) : (A.grid a r).elapsed n = 2*(n : ℤ)*A.P.lift r.i+A.fees a r n := by
  have f (i : ℕ) : (A.grid a r).cost i =
      2*A.P.lift r.i+A.fee a r ((i : ℤ)+1) := by
    change (A.cross a r ((i : ℤ)+1)).len-2*Cell.half A.P = _
    rw [A.crossLength]; ring
  simp only [Grid.elapsed,f,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,fees]
  ring

theorem stripLen : (A.strip a r).path.len =
    A.P.Z + 2*A.P.cells*A.P.lift r.i + A.fees a r A.P.cells.toNat := by
  have h := (A.grid a r).totalLen (n := A.P.cells.toNat) (Z := A.P.Z) A.P.gridLength
  rw [A.elapsed,Int.toNat_of_nonneg A.P.cellCount.1,←add_assoc] at h
  exact h

theorem stripSites {z : Site} (m : (A.strip a r).path.visits z) :
    (z.2 = A.P.height r.i ∧ ∀ j : ℤ, 1 ≤ j → j ≤ A.P.cells →
      Cell.half A.P ≤ |z.1-j*A.P.step|) ∨
    ∃ j : ℤ, 1 ≤ j ∧ j ≤ A.P.cells ∧ (A.cross a r j).visits z := by
  have t := (A.grid a r).totalSites (n := A.P.cells.toNat) (Z := A.P.Z)
    (last := A.P.gridLength) m
  rcases t with ⟨h,g⟩|⟨i,h,p⟩
  · rw [Int.toNat_of_nonneg A.P.cellCount.1] at g
    exact Or.inl ⟨h,g⟩
  exact Or.inr ⟨(i : ℤ)+1,by omega,by omega,p⟩

end Single
end TriAPX.Patch
