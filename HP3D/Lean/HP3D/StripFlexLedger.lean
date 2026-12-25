module

public import HP3D.StripFlexCuts

/-! Keep 28 ages for ordinary, compressed and crossing rows. The same 21-bit fields retain the earlier fee interpretation. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Flex
open Train Burst

namespace Packed
open Burst.Lane HP3D.Wide

abbrev Good (v : ℕ) := Safe 20 9800 v
def owed (v : ℕ) : Debt :=
  fun a p j r => a<28 ∧ j<175 ∧ Lane.Claims (digit 20 v (Lane.slot a p j)) a r

def has (x y : ℕ) := ∀ a p j r, owed y a p j r → owed x a p j r
def menu (t : Bool → List Burst.Shape) (h : Tape) (w : ℕ) := interpret t h.flags (owed w)

variable {a j u v : ℕ} {r : ℤ}

theorem atSlot (p : Bool) (l : a<28) (h : j<175) : Lane.slot a p j < 9800 := by
  have := column p h
  unfold Lane.slot
  omega

theorem enlarge (g : ∀ i<9800, digit 20 u i ≤ digit 20 v i) : has v u := by
  rintro a p j r ⟨l,h,c⟩
  exact ⟨l,h,c.weaken (g _ (atSlot p l h))⟩

theorem maximum (l : Good u) (h : Good v) :
    has (merge 20 9800 u v) u ∧ has (merge 20 9800 u v) v := by
  constructor <;> apply enlarge <;> intro i m <;> rw [Lane.bigger l h m]
  · exact le_max_left ..
  · exact le_max_right ..

theorem union (u v : ℕ) : has (Lane.stack u v) u ∧ has (Lane.stack u v) v := by
  constructor <;> apply enlarge <;> intro i _ <;> rw [Lane.stack,digit_or]
  · exact Nat.left_le_or
  · exact Nat.right_le_or

theorem entryFee (p : Bool) (l : a < 28) (h : j < 175) (g : Lane.Range r) :
    owed (Lane.point a p j r) a p j r := by
  refine ⟨l,h,?_⟩
  have t : (r+786432-1200*a).toNat < Wide.base 20 := by
    change _ < 2097152
    unfold Lane.Range at g
    omega
  rw [Lane.point,digit]
  change Lane.Claims (((r+786432-1200*a).toNat <<< (21*Lane.slot a p j)) >>> (21*Lane.slot a p j)
    % Wide.base 20) a r
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,Nat.mul_div_cancel _ (Nat.two_pow_pos _),
    Nat.mod_eq_of_lt t]
  unfold Lane.Claims
  unfold Lane.Range at g
  omega

end Packed

end Flex

end Detour.Library
end HP3D.Profile.Runs.Strip
