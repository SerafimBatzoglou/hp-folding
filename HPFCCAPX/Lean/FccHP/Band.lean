module

public import FccHP.Density

/-! In physical axial coordinates the window expands by at most M on
each side. With one parity per row this costs just M more pairs per row. -/
@[expose] public section
namespace FccHP.Fold.Panel
variable {w : Word} {f : Fold w} {N k M : ℕ} {l u z j L U : ℤ}
  {b : Piece w k M} (a : f.Panel N)

def slots (L U z r : ℤ) (M : ℕ) :=
  Finset.Icc (L+(z-r-M)/2) (U+(z-r-M)/2+M)

theorem slots_card (h : L ≤ U) (z r : ℤ) (M : ℕ) :
    (slots L U z r M).card = (Finset.Icc L U).card + M := by
  rw [slots,Int.card_Icc,Int.card_Icc]
  omega

def band (l u z L U : ℤ) (M : ℕ) :=
  (Finset.Icc l u).biUnion fun r => a.window {r} (slots L U z r M)

theorem band_card (h : L ≤ U) (l u z : ℤ) (M : ℕ) :
    (a.band l u z L U M).card ≤ 2 * (Finset.Icc l u).card * ((Finset.Icc L U).card+M) := by
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _r ∈ Finset.Icc l u, 2*((Finset.Icc L U).card+M) := by
      apply Finset.sum_le_sum
      intro r _
      simpa only [Finset.card_singleton,one_mul,slots_card h] using a.window_card {r} (slots L U z r M)
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,← mul_assoc,mul_comm _ 2]

theorem in_band (mz : Margin N M z) (mj : Margin N M j)
    (bounds : L ≤ j ∧ j ≤ U) (first : f.pos b.start = a.outer z j)
    (conf : a.Confined l u b.len (f.prefixPath b.start)) :
    b.letters.image f.pos ⊆ a.band l u z L U M := by
  intro y hy
  obtain ⟨i,m,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨r,hr,rfl⟩ := b.mem.mp m
  have len : b.len ≤ M := b.bound
  have sz : Margin N b.len z := by unfold Margin at *; omega
  have sj : Margin N b.len j := by unfold Margin at *; omega
  have init : f.prefixPath b.start 0 = a.outer z j := (f.prefix_start _).trans first
  obtain ⟨t,s,lo,hi,e,pair⟩ := a.inside_travel sz sj (b.walk f).alternating (.inr init) conf hr
  refine Finset.mem_biUnion.mpr ⟨t,Finset.mem_Icc.mpr ⟨lo,hi⟩,
    a.window_mem (Finset.mem_singleton_self t) ?_ pair⟩
  unfold Within at e
  rw [slots,Finset.mem_Icc]
  omega

end FccHP.Fold.Panel
