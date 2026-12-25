module

public import HP3D.CompactPairedItems

/-! Verify the paired selection and the two orientations of its twenty run products. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Paired

open Credits

def items : List Item := [
  ⟨4,67,179,false,.blank⟩,⟨4,67,178,true,.blank⟩,⟨6,134,124,false,.single⟩,
  ⟨6,135,124,false,.mass⟩,⟨12,147,126,false,.single⟩,⟨12,148,126,false,.mass⟩,
  ⟨12,149,126,false,.mass⟩,⟨12,150,126,false,.mass⟩,⟨4,158,128,false,.single⟩,
  ⟨4,159,128,false,.mass⟩,⟨4,160,128,false,.mass⟩,⟨4,161,128,false,.mass⟩,
  ⟨12,167,126,false,.blank⟩,⟨4,167,128,false,.blank⟩,⟨4,169,128,false,.blank⟩,
  ⟨4,172,51,false,.blank⟩,⟨4,173,51,false,.single⟩,⟨4,181,179,false,.single⟩,
  ⟨12,130,124,true,.single⟩,⟨6,131,124,true,.single⟩,⟨12,132,124,true,.mass⟩,
  ⟨6,133,124,true,.mass⟩,⟨12,136,125,true,.single⟩,⟨6,137,125,true,.single⟩,
  ⟨6,138,125,true,.mass⟩,⟨12,139,125,true,.mass⟩,⟨6,140,125,true,.mass⟩,
  ⟨12,141,125,true,.mass⟩,⟨6,142,125,true,.mass⟩,⟨12,143,126,true,.single⟩,
  ⟨12,144,126,true,.mass⟩,⟨12,145,126,true,.mass⟩,⟨12,146,126,true,.mass⟩,
  ⟨12,151,127,true,.single⟩,⟨12,152,127,true,.mass⟩,⟨12,153,127,true,.mass⟩,
  ⟨12,154,127,true,.mass⟩,⟨4,155,128,true,.single⟩,⟨4,156,128,true,.mass⟩,
  ⟨4,157,128,true,.mass⟩,⟨4,162,129,true,.single⟩,⟨4,163,129,true,.mass⟩,
  ⟨4,164,129,true,.mass⟩,⟨4,165,129,true,.mass⟩,⟨4,166,129,true,.blank⟩,
  ⟨6,167,125,true,.blank⟩,⟨12,167,127,true,.blank⟩,⟨4,167,129,true,.blank⟩,
  ⟨6,168,125,true,.blank⟩,⟨12,168,126,true,.blank⟩,⟨12,168,127,true,.blank⟩,
  ⟨4,168,128,true,.blank⟩,⟨4,168,129,true,.blank⟩,⟨4,169,129,true,.blank⟩,
  ⟨12,172,125,true,.blank⟩,⟨12,173,125,true,.single⟩,⟨4,180,51,true,.single⟩,
  ⟨4,181,178,true,.single⟩]

def runs : List Row := [
  (10,[30,317]),(4,[30,32,316]),(4,[54,311,315]),
  (4,[55,315,317]),(8,[51,348]),(8,[41,51,349]),
  (2,[51,56,337]),(2,[43,51,338]),(1,[51,51,343,343]),
  (10,[34,351]),(10,[25,70,361]),(10,[70,86,362]),
  (10,[72,366]),(10,[71,363]),(10,[25,71,364]),
  (10,[71,86,365]),(10,[72,86,368]),(10,[73,369]),
  (10,[73,86,371]),(10,[33,36,338]),(10,[31,316]),
  (4,[30,316,318]),(4,[25,29,340]),(4,[29,31,341]),
  (8,[62,337]),(8,[63,327,337]),(2,[51,337,342]),
  (2,[52,329,337]),(1,[57,57,337,337]),(10,[65,320]),
  (10,[75,311,356]),(10,[76,356,372]),(10,[80,358]),
  (10,[77,357]),(10,[78,311,357]),(10,[79,357,372]),
  (10,[82,358,372]),(10,[83,359]),(10,[85,359,372]),
  (10,[52,319,322])]

def chosen := losses ++ Slot.base ++ runs ++ items.map (Item.row 0 286) ++
  items.map (Item.row 286 0)

set_option maxHeartbeats 22000000 in
theorem selection : chosen.length = 237 ∧ Slot.covered chosen := by
  unfold Slot.covered
  decide +kernel

def levels (z : ℕ → ℝ) (i j : ℕ) :=
  let u := z (i+86)
  let μ := z (i+25)
  5/4*(z (i+34)*z (j+65) + μ*z (i+70)*z (j+75) + z (i+70)*u*z (j+76)
    + z (i+72)*z (j+80) + z (i+71)*z (j+77) + μ*z (i+71)*z (j+78)
    + z (i+71)*u*z (j+79) + z (i+72)*u*z (j+82)
    + z (i+73)*z (j+83) + z (i+73)*u*z (j+85) + z (i+33)*z (i+36)*z (j+52))

def extras (z : ℕ → ℝ) (i j : ℕ) :=
  let y := z (i+51)
  5/4*z (i+30)*z (j+31) + 1/2*z (i+30)*z (i+32)*z (j+30)
    + 1/2*z (j+29)*(z (i+54)*z (j+25)+z (i+55)*z (j+31))
    + y*(z (j+62)+z (i+41)*z (j+63)) + 1/4*y*z (j+51)*z (i+56)
    + 1/4*y*z (j+52)*z (i+43) + 1/8*y*y*(z (j+57)*z (j+57))
    + levels z i j

set_option maxHeartbeats 7000000 in
theorem values (z : ℕ → ℝ) :
    sum z runs / 8 = extras z 0 286 + extras z 286 0 := by
  norm_num [sum,runs,term,extras,levels]
  ring

def raw (z : ℕ → ℝ) (i j : ℕ) :=
  Slot.block z i j + extras z i j + sum z (items.map (Item.row i j))/8

theorem kept {p : ArcId → ℝ} (h : Flow p) :
    7/2 + col p 2 - (9*col p 1 - Run.discount (col p)) * (col p 2 + col p 4) +
      raw (col p) 0 286 + raw (col p) 286 0 + Merge.squares (col p) ≤ score (col p) := by
  have t := Slot.retain h selection.2
  rw [chosen,Credits.join,Credits.join,Credits.join,Credits.join,loss_eq] at t
  unfold score raw
  linarith only [Run.upper h,t,Slot.expand (col p),values (col p)]

end Paired

end
end HP3D.Profile.Compact
