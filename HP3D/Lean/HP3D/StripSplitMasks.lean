module

public import HP3D.StripSplitContacts

/-! Three nonzero destination masks suffice to cover the ordinary rows and all the crossings. Only two minimal dense extra sets need to be tested against each of them. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour.Library.Dense

def envelope : ℕ := 0x780000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c0000000000000000000000000000000000000000000000000000000380000001e0000000fc0000007f0000003f8000000fe0000007f000000080000

def upper : ℕ → ℕ
  | 428 => 0x140000000f0000000380000001c00000007000000000000
  | 429 => 0x80000000080000002e000000090000000600000000e000000080000
  | 462 => 0x180000000a00000006c0000000d0000000580000001800000000000000000000
  | _ => 0

def splitTest (p : Panel) :=
  included p.E envelope &&
    [2,6].all (fun j =>
      decide (send envelope upper p ≤ p.across (row false j)) &&
      decide (receive upper p ≤ (row false j).across p))

def dominates (j : ℕ) :=
  included (row false 2).E (row false j).E || included (row false 6).E (row false j).E

set_option maxRecDepth 24000
set_option maxHeartbeats 15000000

theorem minima : (List.range 47).all dominates = true := by decide +kernel

theorem split_cert : allRows.all (fun b => splitTest b.panel) = true := by decide +kernel

end Detour.Library.Dense

end HP3D.Profile.Runs.Strip
