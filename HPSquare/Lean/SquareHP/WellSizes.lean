module

public import SquareHP.DecodeDiagram

/-! Exact scaled radii of the three kinds of pieces. The only rounding
    operations are divisions by two, with parity proved before use. -/
@[expose] public section
namespace SquareHP.Strip

structure Units (Z L a e : ℤ) : Prop where
  pos : 0 < Z
  even : Z % 4 = 0
  error : 0 ≤ e
  tolerance : 120*e < a
  trim : a ≤ L
  fine : 1000*L ≤ Z
  paired : L % 2 = 0

structure Label (Z t : ℤ) : Prop where
  lower : 0 ≤ t
  upper : 1000*t ≤ Z
  even : t % 4 = 0

def coverRad (Z : ℤ) (_ : ℕ) := 17*Z/2

def tokenRad (Z L t : ℤ) (j : ℕ) :=
  if j = 0 ∨ j = 4 then 13*Z-t/2-L
  else if j = 2 then 12*Z-20*t else 11*Z+23*(t/2)

def frameRad (Z x y z : ℤ) (j : ℕ) :=
  if j = 0 ∨ j = 9 then 44*Z else if j = 3 ∨ j = 6 then 38*Z
  else if j ≤ 2 then 30*Z+x else if j ≤ 5 then 30*Z+y else 30*Z+z

def frameWidth (Z x y z : ℤ) := 688*Z+4*(x+y+z)

theorem extent_zero (r : ℕ → ℤ) : extent r 0 = 0 := by simp [extent]

variable {Z L a e t x y z : ℤ}

theorem cover_width (S : Units Z L a e) : extent (coverRad Z) 30 = 510*Z := by
  have := S.even
  simp only [extent,coverRad,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  norm_num
  omega

theorem token_width (b : Label Z t) (L : ℤ) : extent (tokenRad Z L t) 5 = 120*Z+4*t-4*L := by
  have := b.even
  norm_num [extent,Finset.sum_range_succ,tokenRad]
  omega

theorem frame_width (Z x y z : ℤ) : extent (frameRad Z x y z) 10 = frameWidth Z x y z := by
  norm_num [extent,Finset.sum_range_succ,frameRad,frameWidth]
  omega

theorem cover_bounds (S : Units Z L a e) (j : ℕ) :
    2*coverRad Z j = 17*Z ∧ coverRad Z j % 2 = 0 := by
  have := S.even
  unfold coverRad
  omega

theorem token_bounds (S : Units Z L a e) (b : Label Z t) (j : ℕ) :
    11*Z ≤ tokenRad Z L t j ∧ tokenRad Z L t j ≤ 13*Z ∧ tokenRad Z L t j % 2 = 0 := by
  obtain ⟨_,_,_,_,_,_,_⟩ := S
  obtain ⟨_,_,_⟩ := b
  unfold tokenRad
  split_ifs <;> omega

theorem frame_bounds (S : Units Z L a e) (u : Label Z x) (v : Label Z y) (w : Label Z z) (j : ℕ) :
    30*Z ≤ frameRad Z x y z j ∧ frameRad Z x y z j ≤ 44*Z ∧ frameRad Z x y z j % 2 = 0 := by
  have := S.even
  obtain ⟨_,_,_⟩ := u
  obtain ⟨_,_,_⟩ := v
  obtain ⟨_,_,_⟩ := w
  unfold frameRad
  split_ifs <;> omega

theorem frame_range (u : Label Z x) (v : Label Z y) (w : Label Z z) :
    688*Z ≤ frameWidth Z x y z ∧ frameWidth Z x y z ≤ 689*Z ∧ frameWidth Z x y z % 4 = 0 := by
  obtain ⟨_,_,_⟩ := u
  obtain ⟨_,_,_⟩ := v
  obtain ⟨_,_,_⟩ := w
  unfold frameWidth
  omega

end SquareHP.Strip
