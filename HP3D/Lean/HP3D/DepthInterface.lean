module

public import HP3D.DepthCentral

/-! A simultaneous expected lower bound across the interface between the two faces, losing one boundary row. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section

variable {k s W w n : ℕ} {p : ℕ → ℝ} {δ : ℝ} {r t : Fin n → Row k} [NeZero s]

theorem central_paid (g : ∀ i, Ready p δ W w s (r i)) (h : ∀ i, Ready p δ W w s (t i))
    (v : 0 ≤ p 0 ∧ p 0 ≤ 1) (d : 0 ≤ δ) :
    (strip W w).card * ((n-1:ℕ):ℝ)*3*(p 0^2-2*δ) ≤
    expect (fun a : Index n → Fin s => (links (carried w r false a) (carried w t true a):ℝ)) := by
  let I := strip W w ×ˢ (Ico 1 n ×ˢ (univ : Finset (Fin 3)))
  have u : (∑ _ ∈ I, (p 0^2-2*δ)) = (strip W w).card * ((n-1:ℕ):ℝ)*3*(p 0^2-2*δ) := by
    rw [sum_const,nsmul_eq_mul]
    simp only [I,card_product,card_univ,Fintype.card_fin,Nat.card_Ico,Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [← u]
  apply pay_links _ _ Interface.edge _ Interface.inject.injOn
  rintro ⟨x,i,b⟩ e
  exact Interface.cross g h v d x i b (mem_product.mp e).1
    (mem_product.mp (mem_product.mp e).2).1

end

end HP3D.Profile.Runs.Depth
