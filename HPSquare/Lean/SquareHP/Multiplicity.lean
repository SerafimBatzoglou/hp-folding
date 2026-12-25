module

public import SquareHP.Footprints

/-! Free pieces must fit into the columns outside all trimmed frames. -/
@[expose] public section
namespace SquareHP.Strip
variable {ι : Type} {F : Finset ι}

theorem column_budget (B : ι → Finset ℤ) (W : Finset ℤ)
    (incl : ∀ i ∈ F, B i ⊆ W)
    (load : ∀ x, (F.filter fun i => x ∈ B i).card ≤ 5) :
    (∑ i ∈ F, ((B i).card : ℤ)) ≤ 5*(W.card:ℤ) := by
  have rows (i) (m : i ∈ F) : (B i).card = ∑ x ∈ W, if x ∈ B i then 1 else 0 := by
    have t : W.filter (fun x => x ∈ B i) = B i := by
      ext x
      exact Finset.mem_filter.trans ⟨And.right,fun a => ⟨incl i m a,a⟩⟩
    rw [← Finset.sum_filter,t,Finset.sum_const,smul_eq_mul,mul_one]
  have h : (∑ i ∈ F, (B i).card) ≤ 5*W.card := by
    rw [Finset.sum_congr rfl rows,Finset.sum_comm]
    have a : (∑ x ∈ W, ∑ i ∈ F, if x ∈ B i then 1 else 0) ≤ ∑ _ ∈ W, 5 := by
      apply Finset.sum_le_sum
      intro x _
      rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
      exact load x
    rwa [Finset.sum_const,smul_eq_mul,mul_comm] at a
  simpa only [Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat] using Int.ofNat_le.mpr h

namespace Packing
variable {I D : Finset ι} {n : ι → ℕ} {r : ι → ℕ → ℤ}
  {p : ι → ℕ → Site} {v : ι → Site} {Q Z e : ℤ}
  (G : Packing I D n r p v Q Z e) {S : ι → Section}
  (pos : 0 ≤ e) (small : 7*e < 2*Z)
  (live : ∀ i ∈ F, i ∈ I ∧ i ∉ D)
  (c : ∀ i ∈ F, (S i).Covered (n i) (r i) (p i))
  (size : ∀ i ∈ F, 17*Z ≤ 2*(S i).radius)
include G pos small live c size

theorem multiplicity (x : ℤ) :
    (F.filter fun i => x ∈ (S i).footprint (n i) (r i) (p i) e).card ≤ 5 := by
  apply five_levels (S := S) pos small
  · intro i h
    obtain ⟨m,t⟩ := Finset.mem_filter.mp h
    have := Finset.mem_Ico.mp (Finset.mem_sdiff.mp t).1
    exact G.inside (live i m).1 (live i m).2 (c i m) (by omega)
  · exact fun i h => size i (Finset.mem_filter.mp h).1
  intro i a k b ne
  obtain ⟨m1,t1⟩ := Finset.mem_filter.mp a
  obtain ⟨m2,t2⟩ := Finset.mem_filter.mp b
  obtain ⟨j,h1,y1,l1,d1⟩ := (c i m1).interior t1
  obtain ⟨l,h2,y2,l2,d2⟩ := (c k m2).interior t2
  have := d1.vertical d2 pos (G.apart i (live i m1).1 (live i m1).2
    k (live k m2).1 (live k m2).2 ne j h1 l h2)
  unfold Section.Gap
  omega

theorem free_budget (W : Finset ℤ)
    (wide : ∀ i ∈ F, 119*Z+60*e ≤ (S i).hi-(S i).lo)
    (sub : ∀ i ∈ F, Finset.Ico (S i).lo (S i).hi ⊆ W) :
    119*Z*F.card ≤ 5*(W.card:ℤ) := by
  have a := column_budget (F := F) (fun i => (S i).footprint (n i) (r i) (p i) e) W
    (fun i h _ m => sub i h (Finset.mem_sdiff.mp m).1) (G.multiplicity pos small live c size)
  have b : (∑ _i ∈ F, 119*Z) ≤
      ∑ i ∈ F, (((S i).footprint (n i) (r i) (p i) e).card:ℤ) := by
    apply Finset.sum_le_sum
    intro i h
    have := wide i h
    exact le_trans (by omega) ((c i h).length pos)
  rw [Finset.sum_const,nsmul_eq_mul,mul_comm] at b
  exact b.trans a

end Packing
end SquareHP.Strip
