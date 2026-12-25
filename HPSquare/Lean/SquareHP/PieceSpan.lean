module

public import SquareHP.WellSizes

/-! Package the consequences of tangency for a whole piece, without
    prescribing on which side its first index appears. -/
@[expose] public section
namespace SquareHP.Strip

structure Projection (n : ℕ) (r : ℕ → ℤ) (p : ℕ → Site) (s : Section)
    (Q e b width : ℤ) : Prop where
  length : s.hi-s.lo = width
  within : -e ≤ s.lo ∧ s.hi ≤ Q+e
  size : s.radius = b
  level : s.y = (p 0).2
  used : s.Covered n r p

theorem segment_y (r : ℕ → ℤ) (p : ℕ → Site) (v : Site) (l k : ℕ) (b : ℤ) :
    (segment r p v l k b).y = (p 0).2 := by unfold segment; split <;> rfl

theorem segment_b (r : ℕ → ℤ) (p : ℕ → Site) (v : Site) (l k : ℕ) (b : ℤ) :
    (segment r p v l k b).radius = b := by unfold segment; split <;> rfl

namespace Tangent
variable {n : ℕ} {r : ℕ → ℤ} {p : ℕ → Site} {v : Site} {Q Z e b width : ℤ}
  (G : Tangent n r p v Q Z e)
include G

theorem whole (size : n ≤ 30) (pos : 0 < n) (len : extent r n = width)
    (long : 100*Z+2*e < width) (lower : ∀ j, b ≤ r j) :
    Horizontal v ∧ Projection n r p (segment r p v 0 (n-1) b) Q e b width := by
  have h := G.horizontal pos (by omega)
  have k : n-1 < n := by omega
  refine ⟨h,?_,G.within h pos k b,segment_b ..,segment_y ..,G.cover h size (by omega) k
    (fun j _ _ => lower j)⟩
  rw [G.length h pos k,Nat.sub_add_cancel pos,extent_zero,sub_zero,len]

theorem nested {i j k l : ℕ} (h : Horizontal v) (a : l ≤ i) (d : j ≤ k)
    (u : i < n) (w : k < n) (positive : ∀ t, 0 ≤ r t) (b c : ℤ) :
    (segment r p v i j b).Within (segment r p v l k c) 0 := by
  have mono {m t : ℕ} (g : m ≤ t) : extent r m ≤ extent r t := by
    induction t, g using Nat.le_induction with
    | base => exact le_rfl
    | succ t _ ih => rw [extent_succ]; have := positive t; omega
  have := mono a
  have := mono (show j+1 ≤ k+1 by omega)
  obtain ⟨x,y⟩ := G.endpoints h u (d.trans_lt w) b
  obtain ⟨s,t⟩ := G.endpoints h (a.trans_lt u) w c
  unfold Section.Within
  rw [x,y,s,t]
  split <;> omega

end Tangent
end SquareHP.Strip
