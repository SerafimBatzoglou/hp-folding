module

public import HP3D.ColumnWindow

/-! Uniform availability in the emitted stream. Any shift range at least twice the aligned span works, without assuming the chosen endpoints are aligned. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace Columns

theorem segment_part (t : Sample) {b l i n : ℕ} (e : i+n ≤ l) :
    segment (t.partWord b l) i n = t.partWord (b+i) n := by
  simp only [segment,Sample.partWord,List.drop_take,List.drop_drop,List.take_take,
    min_eq_left (by omega : n ≤ l-i),add_assoc]

theorem adjust {s c h : ℕ} {r δ : ℝ} (e : 0 < δ) (d : 24 ≤ δ*s)
    (l : s ≤ c+3) (u : c ≤ s+4) (m : 4 ≤ s)
    (r₀ : 0 ≤ r) (r₁ : r ≤ 1)
    (t : r*c ≤ h+8 + δ/4*c) : r ≤ (h:ℝ)/s+δ := by
  have p : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have x := mul_le_mul_of_nonneg_left
    (show (s:ℝ) ≤ c+3 by exact_mod_cast l) r₀
  have y := mul_le_mul_of_nonneg_left
    (show (c:ℝ) ≤ 2*s by exact_mod_cast (show c ≤ 2*s by omega)) e.le
  rw [← sub_le_iff_le_add,le_div_iff₀ p]
  linarith only [x,y,t,d,r₁]

def Frequent (lo : ℕ) (δ : ℝ) (a : Gaps) (x s : ℕ) :=
  (∀ p : Mask 2, (lo:ℝ)/1000 ≤ (hits p a x s:ℝ)/s + δ) ∧
  (∀ p : Mask 3, max 0 ((4*(lo:ℝ)-1000)/3000) ≤ (hits p a x s:ℝ)/s + δ)

theorem every_window {L : Limit} {lo hi : ℕ} (a : Covers L lo hi) (h : lo ≤ 1000)
    {δ : ℝ} (e : 0 < δ) :
    ∀ᶠ t in L.net, ∀ b l x s : ℕ, b+l ≤ t.len → 2*t.span ≤ s →
      x+s ≤ span (t.partWord b l) → Frequent lo δ (t.partWord b l) x s := by
  have g := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp L.grows
  filter_upwards [abundant a (show 0 < δ/4 by positivity),
    tendsto_atTop.mp L.grows 4,tendsto_atTop.mp g (24/δ)] with t z q w
  intro b l x s f big fits
  obtain ⟨i,n,u,j,d,c,r⟩ := bracket _ fits
  rw [t.size_part f] at u
  have y : t.n ≤ t.span := Nat.le_mul_of_pos_right _ t.mpos
  have p : 24 ≤ δ*s := by
    rw [mul_comm,← div_le_iff₀ e]
    exact le_trans w (Nat.cast_le.mpr (by omega))
  have v := (z (b+i) n (by omega) (by omega)).2
  rw [← segment_part t u] at v
  have lo' : (lo:ℝ) ≤ 1000 := by exact_mod_cast h
  have r' (k : ℕ) (hk : k ≤ 3) (m : Mask k) :
      (good k (segment (t.partWord b l) i n):ℝ) ≤ hits m (t.partWord b l) x s + 8 :=
    by exact_mod_cast (show good k _ ≤ hits m _ x s + 8 by
      specialize r k m; omega)
  constructor
  · intro m
    apply adjust e p d c (by omega) (by positivity) (by linarith only [lo'])
    exact v.1.trans (add_le_add_left (r' 2 (by decide) m) _)
  intro m
  apply adjust e p d c (by omega) (le_max_left _ _) (by rw [max_le_iff]; constructor <;> linarith)
  exact v.2.trans (add_le_add_left (r' 3 (by decide) m) _)

end Columns

end
end HP3D.Profile.Runs
