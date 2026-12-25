module

public import HP3D.StripWallet
public import HP3D.StripSixMasks

/-! The ordinary-row BURST transfer in units of 1/200, including the exact 01 to 10 adjustment. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Burst
open Train

def marker (x : Bool) : ℤ := if x then 1 else 0

def bill10 (x y z : Bool) : ℤ :=
  742-1770*marker x + 1340*marker (x && !y) + 1530*marker (x && y && z)

def cost (x y z : Bool) : ℤ :=
  942-1770*marker x + 1340*marker (!x && y) + 1530*marker (x && y && z)

theorem shift (x y z : Bool) :
    cost x y z = bill10 x y z + 200 + 1340*(marker y-marker x) := by
  cases x <;> cases y <;> cases z <;> decide +kernel

theorem invoice (x y z a b : Bool) :
    (Affine.invoice 3).localCost [x,y,z,a,b] = cost x y z := by
  cases x <;> cases y <;> cases z <;> cases a <;> cases b <;> decide +kernel

def prepaid (i : ℕ) : ℤ := (face i).meter - ((entry i).count:ℤ) - 1

def credit (x : Bool) (u : Flags) (i : ℕ) (r : ℤ) : ℤ :=
  r - 200*(prepaid i + (u.length:ℤ)) - 1340*marker x

theorem pending (x y z : Bool) (u : Flags) (i : ℕ) (r : ℤ) :
    cost x y z + credit y (u++[x]) i r = credit x u i (r + bill10 x y z) := by
  simp only [shift,credit,List.length_append,List.length_cons,List.length_nil]
  push_cast
  ring

theorem transition {i j v : ℕ} {u : Flags} {r s : ℤ} (x y z : Bool)
    (h : u.length=(entry i).count)
    (d : s + bill10 x y z ≤ r + 200*(prepaid j + v)) :
    cost x y z + credit y [] j s ≤ credit x u i r + 200*((face i).meter+v:ℕ) := by
  rw [shift,credit,credit,h,List.length_nil]
  unfold prepaid at *
  omega

end Burst

end Detour.Library
end HP3D.Profile.Runs.Strip
