module

public import HP3D.StripBurstWindow

/-! Fees in units of 1/200. A field represents the downward closure of one raw credit. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Burst.Lane
open HP3D.Wide

/-- The index for a row among the two sides. -/
def col (p : Bool) (j : ℕ) := (if p then 175 else 0) + j
def slot (a : ℕ) (p : Bool) (j : ℕ) := 350*a + col p j

/-- At age a the stored fee is the raw credit plus 786432 minus 1200a.
Values below 524288 denote no request. -/
def Claims (v a : ℕ) (r : ℤ) :=
  524288 ≤ v ∧ r + 786432 ≤ (v:ℤ)+1200*a

def due (v : ℕ) : Debt :=
  fun a p j r => a<24 ∧ j<175 ∧ Claims (digit 20 v (slot a p j)) a r

def Contains (x y : ℕ) := ∀ a p j r, due y a p j r → due x a p j r

variable {u v w a j : ℕ} {p : Bool} {r : ℤ}

theorem column (p : Bool) (h : j<175) : col p j < 350 := by unfold col;split <;> omega

theorem inside (p : Bool) (l : a<24) (h : j<175) : slot a p j < 8400 := by
  have := column p h
  unfold slot
  omega

theorem next (a : ℕ) (p : Bool) (j : ℕ) : slot (a+1) p j = 350+slot a p j := by
  unfold slot
  omega

theorem start (p : Bool) (j : ℕ) : slot 0 p j = col p j := by simp [slot]

theorem Claims.weaken (g : Claims u a r) (l : u ≤ v) : Claims v a r := by
  unfold Claims at *
  omega

theorem Claims.pull {d : ℤ} (l : -1200 ≤ d) (g : Claims u (a+1) r) :
    Claims (u+(d+1200).toNat) a (r+d) := by
  unfold Claims at *
  omega

theorem includes (g : ∀ i<8400, digit 20 u i ≤ digit 20 v i) : Contains v u := by
  rintro a p j r ⟨m,h,c⟩
  exact ⟨m,h,c.weaken (g _ (inside p m h))⟩

abbrev Valid (v : ℕ) := Safe 20 8400 v

theorem both (l : Valid u) (h : Valid v) :
    Contains (merge 20 8400 u v) u ∧ Contains (merge 20 8400 u v) v := by
  constructor <;> apply includes <;> intro i m <;> rw [bigger l h m]
  · exact le_max_left ..
  · exact le_max_right ..

theorem trans (l : Contains u v) (h : Contains v w) : Contains u w :=
  fun _ _ _ _ g => l _ _ _ _ (h _ _ _ _ g)

end Burst.Lane

end Detour.Library
end HP3D.Profile.Runs.Strip
