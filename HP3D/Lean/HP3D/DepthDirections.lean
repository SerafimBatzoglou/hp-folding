module

public import HP3D.DepthVisible

/-! Index the two equal-height directions and the descending diagonal between successive rows. The physical directed edges have distinct indices. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Crossings
abbrev Dir := (ℕ × Bool) ⊕ ℕ

def directions (k : ℕ) : Finset Dir := (range (k+1) ×ˢ univ).disjSum (range k)
def fromY : Dir → ℕ
  | .inl (i,_) => i
  | .inr i => i+1
def toY : Dir → ℕ
  | .inl (i,_) | .inr i => i
def offset : Dir → ℤ
  | .inl (_,true) => 1
  | _ => 0

theorem bounds {k : ℕ} {d : Dir} (h : d ∈ directions k) :
    fromY d ≤ k ∧ toY d ≤ k ∧ 0 ≤ offset d ∧ offset d ≤ 1 := by
  rcases d with ⟨u,w⟩|u
  · cases w <;> simp [directions,fromY,toY,offset] at h ⊢ <;> omega
  simp [directions,fromY,toY,offset] at h ⊢
  omega

def edge (z : ℤ) (a : ℤ × Dir) : Bond :=
  (pointAt a.1 z (fromY a.2),pointAt (a.1-offset a.2) (z+1) (toY a.2))

theorem adjacent (x z : ℤ) (d : Dir) :
    Adj (pointAt x z (fromY d)) (pointAt (x-offset d) (z+1) (toY d)) := by
  unfold pointAt
  change Step _ _
  rcases d with ⟨i,_|_⟩|i <;> simp [step_delta,fromY,toY,offset] <;> decide

theorem unique (a b : Dir) (e : fromY a=fromY b) (f : toY a=toY b)
    (g : offset a=offset b) : a=b := by
  rcases a with ⟨i,_|_⟩|i <;> rcases b with ⟨j,_|_⟩|j <;>
    simp [fromY,toY,offset] at * <;> omega

theorem inject (z : ℤ) : Function.Injective (edge z) := by
  rintro ⟨x,a⟩ ⟨u,b⟩ e
  have g := site_injective (congrArg Prod.fst e)
  have h := site_injective (congrArg Prod.snd e)
  have x₀ := congrFun g 0
  have x₁ := congrFun h 0
  have y₀ := congrFun g 1
  have y₁ := congrFun h 1
  simp only [px,py] at x₀ x₁ y₀ y₁
  exact Prod.ext x₀ (unique a b (by omega) (by omega) (by omega))

noncomputable def due (p : ℕ → ℝ) (δ : ℝ) (d : Dir) :=
  p (fromY d)*p (toY d)-2*δ

theorem total (k : ℕ) (p : ℕ → ℝ) (δ : ℝ) :
    (∑ d ∈ directions k, due p δ d) = transverse k p - 2*δ*(3*k+2) := by
  rw [directions,sum_disjSum,sum_product]
  simp [due,fromY,toY,transverse,sum_sub_distrib,pow_two,
    mul_comm (p (_+1))]
  rw [Finset.mul_sum]
  ring

end Crossings

end HP3D.Profile.Runs.Depth
