module

public import HP3D.StripFlexLiteral

/-! Compute both aligned fees from the encoded window and a checked price table. -/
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

namespace Fast

/-- The 32 prices in window order, offset by 1200. -/
def table : Plan → ℕ
  | .steep => 0x6466466466466466466466465b55b55b55b55b55b55b55b5798798798798798798798798798798798798798798798798
  | .plain => 0x66d66d66d66d66d66d66d66d5fd5fd5fd5fd5fd5fd5fd5fd780780780780780780780780780780780780780780780780
  | .five => 0x66d66d79979966d66d66d66d541541541541541541541541780780780780780780780780780780780780780780780780
  | .six => 0x6746746746746b566a66a66a5fa5fa5fa5fa5fa5fa5fa5fa77a77a77a77a77a77a77a77a77a77a77a77a77a77a77a77a
  | .seven => 0x68b68b636636663663663663573573573573573573573573780780780780780780780780780780780780780780780780
  | .nineteen => 0x68b5e468b68b68b68b68b68b59d59d59d59d59d59d59d59d780780780780780780780780780780780780780780780780
  | .twenty => 0x66d66d6a56a582882882882846a46a46a46a46a46a46a46a780780780780780780780780780780780780780780780780

def rate (q : Plan) (c : ℕ) (b : Bool) : ℕ :=
  (table q >>> (24*(c%16)+(if b then 12 else 0)))%4096

theorem four (q : Plan) : ∀ i : Fin 16, ∀ b : Bool,
    (rate q i b : ℤ) = askAt q (frame i) b + 1200 := by
  cases q <;> decide +kernel

theorem rate_eq (q : Plan) (c : ℕ) (b : Bool) :
    (rate q c b : ℤ) = askAt q (frame c) b + 1200 := by
  have e := four q ⟨c%16,Nat.mod_lt _ (by decide)⟩ b
  change (rate q (c%16) b : ℤ) = askAt q (frame (c%16)) b + 1200 at e
  simp only [rate,Nat.mod_mod,askAt,frame] at e ⊢
  have h (i : ℕ) (hi : i<4) : (c%16).testBit i = c.testBit i := by
    rw [show 16=2^4 by decide,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
  rw [h 3 (by decide),h 2 (by decide),h 1 (by decide),h 0 (by decide)] at e
  exact e

def increase (d v : ℕ) := v + fill 20 9800 d

def alignFees (d e u v : ℕ) : Option ℕ :=
  if d=e then
    let w := increase d (merge 20 9800 u v)
    if Lane.clean 20 9800 w then some w else none
  else
    let i := increase d u
    let j := increase e v
    if Lane.clean 20 9800 i && Lane.clean 20 9800 j then some (merge 20 9800 i j) else none

theorem align_eq (q : Plan) (c u v : ℕ) :
    alignFees (rate q c false) (rate q c true) u v =
    aligned (askAt q (frame c) false) (askAt q (frame c) true) u v := by
  have l := rate_eq q c false
  have r := rate_eq q c true
  have e : rate q c false = rate q c true ↔
      askAt q (frame c) false = askAt q (frame c) true := by omega
  simp only [alignFees,e,aligned,bump,increase,← l,← r,Int.toNat_natCast]
  rfl

end Fast

end Packed

end Flex

end Detour.Library
end HP3D.Profile.Runs.Strip
