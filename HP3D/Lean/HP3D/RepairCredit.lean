module

public import HP3D.EdgeFund

/-! Convert the capacity account into contacts. Locations of
uncredited H's are unrestricted. This also keeps the credits
valid for arbitrary subsets of the moved H's. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide
namespace Fund
variable {D W : Finset Ix} {S B : Finset Site}

theorem payment (e : W ⊆ D)
    (p : Restored W old moved Slide.retained upper S B (D.image old)) :
    4*(W.card:ℝ) + total D W ≤ volume (D.image old) + (volume (B \ S):ℝ) +
      2*links (B \ S) (S \ D.image old) := by
  have g : W.image moved ⊆ B \ S := by
    intro x h
    obtain ⟨i,b,rfl⟩ := mem_image.mp h
    exact p.moved i b
  have k := card_filter_add_card_filter_not (s:=W) (fun i => upper i ∈ D.image old)
  have z := congrArg (Nat.cast (R:=ℝ)) k
  have m := Nat.cast_le (α:=ℝ) |>.mpr (volume_mono g)
  have f := Nat.cast_le (α:=ℝ) |>.mpr p.direct
  push_cast at z f
  rw [identity D W e]
  linarith only [z,f,m]

theorem bound {s : Slide} {a : Gaps}
    (c : credit a B ≤ 10*gain 6 a + 176280) (z : a.length = s.len)
    (d : D ⊆ s.grid) (e : W ⊆ D) (k : s.plane \ D.image old ⊆ B)
    (p : Restored W old moved Slide.retained upper s.plane B (D.image old)) :
    7*(s.len:ℝ) + 2*positives a + 4*W.card + total D W ≤
      2*value 6 a + 18*D.card + 36*(s.w+(s.N:ℝ)) := by
  have t : D.image old ⊆ s.plane := by rw [s.plane_eq]; exact image_mono old d
  have l := loss_identity t k (fun _ h => max_degree h)
  rw [card_image_of_injective _ old_inj] at l
  have := s.plane_min
  unfold credit gain price at c
  have g : 7*s.len + 2*positives a + volume (D.image old) + volume (B \ s.plane) +
      2*links (B \ s.plane) (s.plane \ D.image old) ≤
      2*value 6 a + 18*D.card + 36*(s.w+s.N) := by omega
  have r := Nat.cast_le (α:=ℝ) |>.mpr g
  push_cast at r
  linarith only [r,payment e p]

end Fund

namespace Release
variable {s : Slide} {a : Gaps} {r : ℕ}
variable (h : r+s.len ≤ a.length)

def losses := s.grid.filter (removed h)

theorem save_sub : saves h ⊆ losses h := by
  intro i v
  obtain ⟨g,_,u,_⟩ := mem_filter.mp v
  exact mem_filter.mpr ⟨g,.inr u⟩

theorem combined :
    let b := Profile.segment a r s.len
    7*(s.len:ℝ) + 2*positives b + (∑ i ∈ s.grid, rebate h i) + Fund.total (losses h) (saves h) ≤
      2*value 6 b + (∑ i ∈ s.grid, s.pay a r i) + 36*s.w + 54*s.N := by
  obtain ⟨_,g,b⟩ := earnings_after h
  have l := Fund.bound g (Profile.size h) (filter_subset ..) (save_sub h)
    (kept_all h b) (saved_all h b)
  have e := ledger h
  rw [holes,card_image_of_injective _ old_inj] at e
  dsimp only
  unfold losses at l ⊢
  linarith only [e,l]

end Release
end
end HP3D.Lower.Patch
