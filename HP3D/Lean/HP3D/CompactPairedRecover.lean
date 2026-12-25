module

public import HP3D.CompactPairedFrame

/-! Recover the original slot factors by linear identities, including the two assignments of 178 and 179. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Paired

structure Recovered (z : ℕ → ℝ) (i : ℕ) : Prop where
  I : z (i+30) = z (i+29)-z (i+42)
  P : z (i+51) = z 1-z (i+29)-z (i+52)
  U : z (i+67) = z (i+29)-z (i+61)
  Y : z (i+73) = z (i+51)-z (i+71)
  a : z (i+124) = z (i+51)
  b : z (i+125) = z (i+52)
  c : z (i+126) = z (i+61)+z (i+52)-z (i+42)
  d : z (i+127) = z (i+42)-z (i+52)
  e : z (i+128) = z (i+42)-z (i+61)
  f : z (i+129) = z (i+30)
  r : z (i+178) = z (i+127)
  t : z (i+179) = z (i+126)

theorem recover {z : ℕ → ℝ} {i : ℕ} (a : Data z i) (b : Slot.Data z i) : Recovered z i := by
  refine ⟨?_,?_,?_,?_,a.first,a.second,?_,?_,?_,a.sixth,a.rightA,a.rightB⟩
  · linarith only [b.partI]
  · linarith only [a.omitted]
  · linarith only [a.last]
  · linarith only [a.rest]
  · linarith only [a.third]
  · linarith only [a.fourth]
  · linarith only [a.fifth]

theorem eval1 (t : ℝ) : HP3D.Wide.Tensor.value 1 (fun _ => t) (fun _ => 1) = t := by
  simp [HP3D.Wide.Tensor.value]

end Paired

end
end HP3D.Profile.Compact
