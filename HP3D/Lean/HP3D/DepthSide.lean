module

public import HP3D.DepthStack

/-! Mean surplus over the separate row volumes on one face of the stacked layout. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section

variable {k s W w n : ℕ} {p : ℕ → ℝ} {δ : ℝ} {r : Fin n → Row k} [NeZero s]

def surplus (w : ℕ) (r : Fin n → Row k) (f : Bool) (a : Index n → Fin s) :=
  (volume (carried w r f a):ℝ)-rowSum r f (project a f)

theorem side (g : ∀ i, Ready p δ W w s (r i)) (f : Bool)
    (v : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (d : 0 ≤ δ) :
    2*(((n-1:ℕ):ℝ)*((strip W w).card*(transverse k p-2*δ*(3*k+2)))) ≤
      expect (surplus (s:=s) w r f) := by
  obtain ⟨I,next,c,u⟩ := neighbors n f
  let A (a : Index n → Fin s) := line r f (project a f)
  have t : expect (fun a => 2*∑ i ∈ I, (links (A a i) (A a (next i)):ℝ)) ≤
      expect (surplus (s:=s) w r f) := by
    apply expect.mono
    intro a
    exact le_sub_iff_add_le'.mpr (account r f a u)
  refine le_trans ?_ t
  rw [expect.mul,expect.sum]
  have e (i : Fin n) (h : i ∈ I) : (strip W w).card*(transverse k p-2*δ*(3*k+2)) ≤
      expect (fun a => (links (A a i) (A a (next i)):ℝ)) := by
    have y := u _ h
    have ne : (f,next i) ≠ ((f,i) : Index n) := by
      intro z
      have := congrArg Prod.snd z
      change next i=i at this
      rw [this] at y
      omega
    have j := transverse_paid (g i) (g (next i)) v d ne (heightAt f i)
    rw [← y] at j
    exact j
  have m := sum_le_sum e
  rw [sum_const,nsmul_eq_mul,c] at m
  exact mul_le_mul_of_nonneg_left m (by norm_num)

end

end HP3D.Profile.Runs.Depth
