module

public import HP3D.SixTangent

/-! Five cross-row edge types. Use the two independent row shifts only, retaining the same assignment space used for the returns. -/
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

def low (k : Fin 5) := decide (3 ≤ k.val)
def high (k : Fin 5) := decide (2 ≤ k.val)
def offset (k : Fin 5) : ℤ := if k.val=1 ∨ k.val=4 then 1 else 0

theorem index {k r : Fin 5} (a : low k=low r) (b : high k=high r) (c : offset k=offset r) :
    k=r := by
  apply Fin.ext
  simp only [low,high,decide_eq_decide,offset] at a b c
  split_ifs at c <;> omega

theorem offsets (k : Fin 5) : 0 ≤ offset k ∧ offset k ≤ 1 := by
  unfold offset; split <;> omega

theorem five_sum (f : Fin 5 → ℝ) : ∑ k, f k = f 0 + f 1 + f 2 + f 3 + f 4 := by
  simp [Fin.sum_univ_succ]
  ring

theorem energy_sum (ρ : Bool → ℝ) (δ : ℝ) :
    (∑ k : Fin 5, lowerRate (ρ (low k)) δ * lowerRate (ρ (high k)) δ) = joint ρ δ := by
  rw [five_sum]
  change lowerRate (ρ false) δ * lowerRate (ρ false) δ +
      lowerRate (ρ false) δ * lowerRate (ρ false) δ +
      lowerRate (ρ false) δ * lowerRate (ρ true) δ +
      lowerRate (ρ true) δ * lowerRate (ρ true) δ +
      lowerRate (ρ true) δ * lowerRate (ρ true) δ = _
  unfold joint energy
  ring

variable {ι : Type} {t : Sample} {s : ℕ}

def pair (F : FaceRows ι t) (i j : ι) (x : ℤ) (k : Fin 5) (a : ι → Fin s) :=
  sight s (low k) (F.panel i).line.chunks x (a i) *
    sight s (high k) (F.panel j).line.chunks (x-offset k) (a j)

def five (F : FaceRows ι t) (i j : ι) (x : ℤ) (a : ι → Fin s) :=
  ∑ k, pair F i j x k a

variable [Fintype ι] [DecidableEq ι] [NeZero s]
  {F : FaceRows ι t} {i j : ι} {x W y z : ℤ} {δ : ℝ} {ρ : Bool → ℝ}

theorem expected (rect : F.Rectangle W y z) (p : ∀ i, Prepared (F.panel i))
    (g : ∀ f, Accurate t f (ρ f) δ) (big : t.span+4 ≤ s) (precise : 9 ≤ δ*s)
    (ne : j ≠ i) (a : (s:ℤ) ≤ x) (b : x < W) :
    joint ρ δ ≤ expect (five (s:=s) F i j x) := by
  rw [← energy_sum,show five (s:=s) F i j x = fun a => ∑ k, pair F i j x k a from rfl,
    expect.sum]
  apply sum_le_sum
  intro k _
  unfold pair
  rw [expect.two ne]
  have d := offsets k
  have := rect.width i
  have := rect.width j
  have u := (g (low k)).prob (p i) big precise (x:=x) (by omega) (by omega)
  have v := (g (high k)).prob (p j) big precise (x:=x-offset k) (by omega) (by omega)
  exact mul_le_mul u v (le_max_left _ _) ((le_max_left _ _).trans u)

end MaskRows
end

end Tiles

end HP3D.Profile.Runs
