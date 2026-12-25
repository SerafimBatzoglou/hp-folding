module

public import HP3D.StripFlexBank

/-! Read length-prefixed integers from a single literal in low-to-high order. -/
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

namespace Packet

def takeWords : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, t => t
  | n+1, w, t =>
    let k := w%524288
    ((w >>> 19) &&& ((1 <<< k) - 1)) :: takeWords n (w >>> (19+k)) t

/-- A width, a field of that width, and the remaining high bits. -/
def push (k v w : ℕ) := k + 2^19 * (v + 2^k * w)

theorem head {k v : ℕ} (hk : k < 524288) (hv : v < 2^k)
    (w n : ℕ) (t : List ℕ) :
    takeWords (n+1) (push k v w) t = v :: takeWords n w t := by
  change k < 2^19 at hk
  have l : push k v w % 524288 = k := by
    unfold push
    rw [show 524288=2^19 by decide,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hk]
  have a : push k v w >>> 19 = v + 2^k*w := by
    rw [push,Nat.shiftRight_eq_div_pow,Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt hk,Nat.zero_add]
  rw [takeWords,l,Nat.shiftRight_add,a,Nat.shiftLeft_eq,one_mul,
    Nat.and_two_pow_sub_one_eq_mod,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hv,
    Nat.shiftRight_eq_div_pow,Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
    Nat.div_eq_of_lt hv,Nat.zero_add]

end Packet

end Packed

end Flex

end Detour.Library
end HP3D.Profile.Runs.Strip
