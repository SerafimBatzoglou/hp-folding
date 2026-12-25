module

public import HP3D.StripFlexMove

/-! Splitting any one positive compressed gap into a pair preserves the row and earns its certified bid. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Flex
open Train Burst

def arcAt (d k : ℕ) := d/4096^k%4096

theorem expand {d : ℕ} {l r : Flags} (a : Six.allows d (l++true::r)) (x y : Bool) :
    Quote (l++true::r).length d (l++x::y::r) (bid (arcAt d l.length) [x,y]) := by
  induction l generalizing d with
  | nil =>
    obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp a
    have h : permits (d%4096) [x,y] := by simpa [permits] using p
    have b := Quote.cons (by simp) h (Six.quoted q)
    simpa [arcAt] using b
  | cons z l ih =>
    obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp a
    have b := Quote.cons (a:=[z]) (by simp) p (ih q)
    have k : bid (d%4096) [z] = 0 := by cases z <;> rfl
    simpa [k,arcAt,pow_succ',Nat.div_div_eq_div_mul] using b

theorem pairs (d : ℕ) (x y : Bool) : bid d [x,y] ≤ 7 := by
  have a := Nat.mod_lt (d/8) (by decide : 0<8)
  have b := Nat.mod_lt (d/64) (by decide : 0<8)
  have c := Nat.mod_lt (d/512) (by decide : 0<8)
  cases x <;> cases y <;> simp [bid,premium,ask,plainCost] <;> omega

end Flex

end Detour.Library
end HP3D.Profile.Runs.Strip
