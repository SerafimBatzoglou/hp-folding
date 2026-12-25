module

public import SquareFold.RunPartition
public import SquareFold.SurplusScore

/-! Use the larger directed population q and the smaller number I
of sites with two neighbors. The larger credit G may come from
either direction. -/
@[expose] public section
namespace SquareFold.Middle

structure RunBudget (m W J q I G : ℤ) : Prop where
  low : 0 ≤ I
  high : I ≤ q
  ordinary : 2*G+6*I ≤ 24*q-3*J
  several : W ≤ m-2*q+I → 2*G+4*I ≤ 16*q-2*J
  linear : 7 ≤ q → q^2+q ≤ 2*G+6*I
  mixed : 7 ≤ q → 4*(q^2+q)+(3*q-20)*(q-2*I) ≤ 8*G+24*I

end SquareFold.Middle

namespace SquareFold.Units
open SquareHP Middle Large
variable {w : Word} {s t : Finset (Idx w)}

def population (s t : Finset (Idx w)) (r : Bool) : ℤ :=
  (marks (X r s) (Y r t)).card

def most (s t : Finset (Idx w)) := max (population s t false) (population s t true)

def twiceCount (s t : Finset (Idx w)) :=
  min (((edges s t).card:ℤ)+(isolated s t).card-s.card)
      (((edges s t).card:ℤ)+(isolated t s).card-t.card)

def highCost (s t : Finset (Idx w)) := max (cost s t false) (cost s t true)

theorem total_most (s t : Finset (Idx w)) : ((edges s t).card:ℤ) ≤ 2*most s t := by
  have := edge_count s t
  unfold most population
  omega

theorem twice_eq (s t : Finset (Idx w)) (r : Bool) :
    let p := matrix (X r s) (Y r t)
    twiceCount s t = population s t r - max (p.A+p.n) (p.B+p.m) := by
  have := degree_one r s t
  unfold twiceCount population
  dsimp only at *
  omega

theorem twice_low (s t : Finset (Idx w)) : 0 ≤ twiceCount s t := by
  have := isolated_bound s t
  have := isolated_bound t s
  have := edges_symm s t
  unfold twiceCount
  omega

theorem twice_bounds (s t : Finset (Idx w)) (r : Bool) :
    let q := population s t r
    let I := twiceCount s t
    I ≤ q ∧ (7 ≤ q → q^2+q ≤ 2*cost s t r+6*I) ∧
      (7 ≤ q → 4*(q^2+q)+(3*q-20)*(q-2*I) ≤ 8*cost s t r+24*I) := by
  intro q I
  let p := matrix (X r s) (Y r t)
  have nf : p.n ≤ p.f := Int.ofNat_le.mpr (long_le _ _)
  have mg : p.m ≤ p.g := Int.ofNat_le.mpr (long_le _ _)
  have x : 2*p.f+p.c+p.i+p.A = q := p.sizeX
  have y : 2*p.g+p.d+p.j+p.B = q := p.sizeY
  have := p.ha
  have := p.hb
  have := p.hn
  have := p.hm
  have := p.hc
  have := p.hd
  have := p.hi
  have := p.hj
  have eq : I = q - max (p.A+p.n) (p.B+p.m) := twice_eq s t r
  have e : 4*(q^2+q)+(3*q-20)*(p.A+p.B) ≤ 8*cost s t r + 24*I := by
    have b : 4*(q^2+q)+(3*q-20)*(p.A+p.B) ≤ 8*cost s t r+24*(q-p.A-p.n) ∧
        4*(q^2+q)+(3*q-20)*(p.A+p.B) ≤ 8*cost s t r+24*(q-p.B-p.m) := p.exact_overlap nf mg
    omega
  refine ⟨by omega,fun lo => ?_,fun lo => ?_⟩
  · have := mul_nonneg (show 0 ≤ 3*q-20 by omega) (add_nonneg p.ha p.hb)
    omega
  have := mul_le_mul_of_nonneg_left (show q-2*I ≤ p.A+p.B by omega) (show 0 ≤ 3*q-20 by omega)
  omega

theorem most_bounds (s t : Finset (Idx w)) :
    let q := most s t
    let I := twiceCount s t
    let G := highCost s t
    I ≤ q ∧ (7 ≤ q → q^2+q ≤ 2*G+6*I) ∧
      (7 ≤ q → 4*(q^2+q)+(3*q-20)*(q-2*I) ≤ 8*G+24*I) := by
  dsimp only [most,highCost]
  rcases max_choice (population s t false) (population s t true) with h|h
  · rw [h]
    obtain ⟨a,b,c⟩ := twice_bounds s t false
    exact ⟨a,fun l => by have := b l; omega,fun l => by have := c l; omega⟩
  rw [h]
  obtain ⟨a,b,c⟩ := twice_bounds s t true
  exact ⟨a,fun l => by have := b l; omega,fun l => by have := c l; omega⟩

end SquareFold.Units
