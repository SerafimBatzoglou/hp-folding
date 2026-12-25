module

public import HP3D.SixFive

/-! Sum the five terms over the common interior rectangle. Compare the tangent over the entire face, charging at most five per excess column. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts
noncomputable section
namespace MaskRows

open FaceRows
variable {ι : Type} {t : Sample} {s : ℕ}

def grid (s : ℕ) (W : ℤ) := Finset.Ico (s:ℤ) W

def credit (F : FaceRows ι t) (I : Finset ι) (next : ι → ι) (W : ℤ) (a : ι → Fin s) :=
  ∑ i ∈ I, ∑ x ∈ grid s W, five F i (next i) x a

def area (I : Finset ι) (s : ℕ) (W : ℤ) := I.card * (grid s W).card

variable [Fintype ι]

def size (F : FaceRows ι t) := ∑ i, (F.panel i).line.len

def deficit (F : FaceRows ι t) (I : Finset ι) (s : ℕ) (W : ℤ) :=
  size F - area I s W

variable [DecidableEq ι] [NeZero s] {I : Finset ι} {next : ι → ι}
  {F : FaceRows ι t} {W y z : ℤ} {δ : ℝ} {ρ : Bool → ℝ}

theorem interior (rect : F.Rectangle W y z) (p : ∀ i, Prepared (F.panel i))
    (g : ∀ f, Accurate t f (ρ f) δ) (big : t.span+4 ≤ s) (precise : 9 ≤ δ*s)
    (e : ∀ i ∈ I, F.level (next i)=F.level i+1) :
    joint ρ δ * area I s W ≤ expect (credit (s:=s) F I next W) := by
  have d : joint ρ δ * area I s W = ∑ _i ∈ I, ∑ _x ∈ grid s W, joint ρ δ := by
    simp [area]
    ring
  rw [d]
  unfold credit
  rw [expect.sum]
  apply sum_le_sum
  intro i a
  rw [expect.sum]
  apply sum_le_sum
  intro x b
  obtain ⟨k,h⟩ := Finset.mem_Ico.mp b
  have n : next i ≠ i := by intro w; have := e i a; rw [w] at this; omega
  exact expected rect p g big precise n k h

theorem total_bound (rect : F.Rectangle W y z) (p : ∀ i, Prepared (F.panel i))
    (long : ∀ i, t.span ≤ (F.panel i).len) (g : ∀ f, Accurate t f (ρ f) δ)
    (big : t.span+4 ≤ s) (precise : 9 ≤ δ*s)
    (e : ∀ i ∈ I, F.level (next i)=F.level i+1) (u v : ℕ) :
    totalReserve F u v ≤ expect (credit (s:=s) F I next W) +
      5*deficit F I s W + extra u v δ*size F := by
  have r : totalReserve F u v ≤ (joint ρ δ + extra u v δ)*size F := by
    rw [size,Nat.cast_sum,mul_sum]
    exact sum_le_sum fun i _ => covers g (p i) (long i) u v
  have n : (size F:ℝ) ≤ area I s W + (deficit F I s W:ℝ) := by
    exact_mod_cast (show size F ≤ area I s W + deficit F I s W by unfold deficit; omega)
  obtain ⟨x,y'⟩ := joint_bounds g
  have j := mul_le_mul_of_nonneg_left n x
  have k := mul_le_mul_of_nonneg_right y' (Nat.cast_nonneg (α:=ℝ) (deficit F I s W))
  linarith only [j,k,r,interior rect p g big precise e]

end MaskRows
end

end Tiles

end HP3D.Profile.Runs
