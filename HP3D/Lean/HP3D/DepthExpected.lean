module

public import HP3D.DepthScale

/-! For an injective family of possible edges between two random sets, sum their individual probabilities. Different edges can share shifts and endpoints. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section

def observed (S T : Finset Site) (e : Bond) : ℝ :=
  if e ∈ Lower.bonds S T then 1 else 0

theorem pay_links {ι α : Type} [Fintype α] {I : Finset ι}
    (B C : α → Finset Site) (f : ι → Bond) (u : ι → ℝ)
    (d : Set.InjOn f I)
    (h : ∀ i ∈ I, u i ≤ expect (fun a => observed (B a) (C a) (f i))) :
    ∑ i ∈ I, u i ≤ expect (fun a => (links (B a) (C a):ℝ)) := by
  refine le_trans (sum_le_sum h) ?_
  rw [← expect.sum]
  apply expect.mono
  intro a
  have c := card_le_card (show (I.filter (fun i => f i ∈ Lower.bonds (B a) (C a))).image f ⊆
      Lower.bonds (B a) (C a) by
    intro x g
    obtain ⟨i,q,rfl⟩ := mem_image.mp g
    exact (mem_filter.mp q).2)
  rw [card_image_of_injOn (d.mono (filter_subset _ _)),bonds_card] at c
  simp only [observed,sum_boole]
  exact Nat.cast_le.mpr c

theorem pair_prob {p q x y δ : ℝ} (a : 0 ≤ p ∧ p ≤ 1) (b : 0 ≤ q ∧ q ≤ 1)
    (d : 0 ≤ δ) (u : p ≤ x+δ) (v : q ≤ y+δ) (f : 0 ≤ x) (g : 0 ≤ y) :
    p*q-2*δ ≤ x*y := by
  have m : max 0 (p-δ) ≤ x := max_le f (by linarith)
  have n : max 0 (p-δ) ≤ 1 := max_le zero_le_one (by linarith only [a.2,d])
  have y₁ := mul_le_mul_of_nonneg_right (le_max_right 0 (p-δ)) b.1
  have y₂ := mul_le_mul_of_nonneg_left v (le_max_left 0 (p-δ))
  linarith only [y₁,y₂,mul_le_mul_of_nonneg_right b.2 d,mul_le_mul_of_nonneg_right n d,
    mul_le_mul_of_nonneg_right m g]

theorem independent {ι β : Type} [Fintype ι] [Fintype β] [Nonempty β] [DecidableEq ι]
    {i j : ι} {B C : (ι → β) → Finset Site} {f g : β → ℝ} {p q δ : ℝ} {e : Bond}
    (ne : j ≠ i) (a : 0 ≤ p ∧ p ≤ 1) (b : 0 ≤ q ∧ q ≤ 1) (d : 0 ≤ δ)
    (u : p ≤ expect f+δ) (v : q ≤ expect g+δ)
    (l : ∀ z, 0 ≤ f z) (r : ∀ z, 0 ≤ g z)
    (h : ∀ x, f (x i)*g (x j) ≤ observed (B x) (C x) e) :
    p*q-2*δ ≤ expect (fun x => observed (B x) (C x) e) := by
  have m : 0 ≤ expect f := by rw [← expect.const (α:=β) 0]; exact expect.mono l
  have n : 0 ≤ expect g := by rw [← expect.const (α:=β) 0]; exact expect.mono r
  have t := pair_prob a b d u v m n
  rw [← expect.two ne] at t
  exact t.trans (expect.mono h)

end

end HP3D.Profile.Runs.Depth
