module

public import SquareHP.Horizontal

/-! Separate three height ranges. Away from the five baseline rows
    only exceptional spacers can occur. Above the numbered marks
    only the square protrusions can occur. -/
@[expose] public section
namespace SquareHP.Draw
open Climb

def band (p : Site) := 0 ≤ p.2 ∧ p.2 ≤ 4
def shallow (h : ℕ) (p : Site) := -(h:ℤ) < p.2 ∧ p.2 < 4+(h:ℤ)
def projects (d : ℕ) (p : Site) := 0 ≤ p.1 ∧ p.1 ≤ d

structure Bounds (d h : ℕ) (l u : ℤ) (height : ℕ) (p : Site) : Prop where
  near : shallow h p → projects d p
  width : l ≤ p.1 ∧ p.1 ≤ u
  tall : -(height:ℤ) ≤ p.2 ∧ p.2 ≤ 4+(height:ℤ)

theorem bank_bounds {O I : Site → Prop} {d h b r : ℕ} {l u : ℤ}
    (left : l ≤ 0) (right : d ≤ u)
    (ok : ∀ p, O p ∨ I p → (p.2 < h → projects d p) ∧ (l ≤ p.1 ∧ p.1 ≤ u) ∧
      -1 ≤ p.2 ∧ p.2 ≤ b)
    {p : Site} (hit : bank O I d r p) : Bounds d h l u b p := by
  have low (a : lower O p ∨ lower I p) : Bounds d h l u b p := by
    obtain ⟨m,w,y⟩ := ok (down p) a
    simp only [down] at m w y
    exact ⟨fun s => m (by unfold shallow at s; omega),w,by omega⟩
  have high (a : upper O p ∨ upper I p) : Bounds d h l u b p := by
    obtain ⟨m,w,y⟩ := ok (p.1,p.2-4) a
    dsimp only at m w y
    exact ⟨fun s => m (by unfold shallow at s; omega),w,by omega⟩
  unfold bank at hit
  split_ifs at hit
  · exact low (.inl hit)
  · exact low (.inr hit)
  · unfold rect at hit
    exact ⟨fun _ => by unfold projects; omega,by omega,by omega⟩
  · exact high (.inr hit)
  exact high (.inl hit)

theorem active_bounds {h z r : ℕ} {l : ℤ} {p : Site} (left : l ≤ 0)
    (right : 118 ≤ l+z+1) (hit : activeShape h z l r p) :
    Bounds 118 h l (l+z+1) (h+z+1) p := by
  refine bank_bounds left (by omega) ?_ hit
  intro q g
  simp only [roof,leg,Between,rect,inner,chamber,stem,projects,Nat.cast_add,
    Nat.cast_one,Nat.cast_ofNat] at g ⊢
  rcases g with a|a <;> omega

theorem mark_bounds {h V r : ℕ} {p : Site} (lo : 4 ≤ V) (hit : markShape V r p) :
    Bounds V h 0 V V p := by
  refine bank_bounds le_rfl le_rfl ?_ hit
  intro q g
  simp only [rim,rect,inner,chamber,stem,projects,Nat.cast_add,Nat.cast_one,Nat.cast_zero] at g ⊢
  omega

theorem flat_bounds {r d : ℕ} {p : Site} (hr : r ≤ 4) (hit : rect 0 r (d+1) 1 p) :
    projects d p ∧ band p := by
  unfold rect at hit
  unfold projects band
  omega

end SquareHP.Draw
