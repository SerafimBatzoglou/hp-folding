module

public import HP3D.Menu

/-! Absolute translations cancel. All 128 lower bounds in BORROW
are tested on actual pairs of FCC layers at levels zero and one. -/
@[expose] public section
namespace HP3D.Lower.Menu
open FccHP Grid Finset

def crossing (p : Bool) (i j : Tile) : ℕ :=
   [13,14,14,15,15,14,15,15,
    14,15,16,17,18,15,17,17,
    14,15,15,16,16,16,17,17,
    15,16,17,18,19,18,19,20,
    15,17,17,19,20,19,21,22,
    13,13,16,17,17,17,18,18,
    15,16,18,19,20,19,20,21,
    15,16,18,20,21,20,22,23,
    13,14,14,15,14,14,15,15,
    14,15,16,17,18,16,17,18,
    14,15,15,16,16,16,17,17,
    15,16,17,18,19,18,19,20,
    14,17,17,19,20,17,21,22,
    14,15,16,17,16,17,18,18,
    15,16,18,19,20,19,20,21,
    15,17,18,20,21,19,22,23].getD
    ((if p then 64 else 0) + 8*i.val + j.val) 0

theorem translate (j : Tile) (x z a c : ℤ) :
    shift (site (pt a 0 c)) (region j x z) = region j (x+a) (z+c) := by
  rw [region,shift,image_union,← shift,← shift,bar_shift,bar_shift,
    add_zero,add_zero,region,add_right_comm x (offset j true)]

set_option maxHeartbeats 4000000 in
theorem internal : ∀ j : Tile, volume (region j 0 0) = 2*inside j := by decide +kernel

theorem region_volume (j : Tile) (x z : ℤ) : volume (region j x z) = 2*inside j := by
  have e := volume_shift (site (pt x 0 z)) (region j 0 0)
  rw [translate,zero_add,zero_add] at e
  exact e.trans (internal j)

def delta (p : Bool) (i j : Tile) (b : Bool) := offset i p - offset j p - side b

set_option maxHeartbeats 12000000 in
theorem crosses : ∀ (p : Bool) (i j : Tile), ∃ b : Bool,
    links (region i 0 0) (region j (delta p i j b) 1) = crossing p i j := by
  decide +kernel

theorem connect (p : Bool) (i j : Tile) (x z : ℤ) :
    ∃ u, Joinable (port i p x z) (port j p u (z+1)) ∧
      links (region i x z) (region j u (z+1)) = crossing p i j := by
  obtain ⟨b,h⟩ := crosses p i j
  have e := links_shift (site (pt x 0 z)) (region i 0 0) (region j (delta p i j b) 1)
  rw [translate,translate,zero_add,zero_add,add_comm (1:ℤ),h] at e
  refine ⟨_,⟨rfl,rfl,?_⟩,e⟩
  simp only [port,px,delta]
  cases b <;> simp [side] <;> omega

end HP3D.Lower.Menu
