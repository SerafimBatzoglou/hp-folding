module

public import FccHP.VisitTrack

/-! Construct the forward walk on the actual compiled word.
The lengths of the two arms determine the marker gaps. -/
@[expose] public section
namespace FccHP.Stack
open Route Letter
variable {m n q k M : ℕ} {L : Alphabet q k M} {b : Tag q} {V : Visit} {s t x : ℤ}

namespace Visit

structure Fits (V : Visit) (L : Alphabet q k M) (b : Tag q) : Prop where
  left : V.a - V.l = L.half b.flip
  right : V.r - V.a = L.half b

def place (V : Visit) (w : Word) : Fold w where
  pos i := cart (V.point i.val)
  lattice _ := lattice _
  unique := fun _ _ h => Fin.ext (Int.ofNat_inj.mp (V.injective (cart_inj h)))
  step i j h := by
    have adj := V.move i.val
    rw [show (i.val : ℤ)+1 = j.val by omega] at adj
    exact adj

def firstSite (V : Visit) := cart (V.l,V.y-1,V.z)
def lastSite (V : Visit) := cart (V.r,V.y+1,V.z)

namespace Fits
variable (e : V.Fits L b)
include e

theorem ends : (V.place (L.visit b)).Pins V.firstSite V.lastSite := by
  have left := e.left
  have right := e.right
  have lp := L.half_pos b.flip
  have rp := L.half_pos b
  have len := L.visit_length b
  refine ⟨L.visit_pos b,?_,?_⟩
  · intro i hi
    apply congrArg cart
    rw [point,ite_eq_left (by unfold mid; omega)]
    simp [hi]
  · intro i hi
    apply congrArg cart
    rw [point,ite_eq_right (by unfold mid; omega),ite_eq_right (by unfold mid; omega)]
    simp [mid]
    omega

theorem mid_H : cart (V.a,V.y,V.z) ∈ (V.place (L.visit b)).black := by
  have len := L.visit_length b
  have midVal : V.mid = 2*(L.half b.flip : ℤ) := by rw [mid,e.left]
  let i : Idx (L.visit b) := ⟨2*L.half b.flip,by omega⟩
  have text := (Prints.all (L.visit b)).after.before
  have read : (L.visit b).get i = H := text.single (by simp [i])
  refine Finset.mem_image.mpr ⟨i,mem_hs.mpr read,?_⟩
  change cart (V.point i.val) = _
  rw [point,ite_eq_right (by dsimp [i]; omega),ite_eq_left (by dsimp [i]; omega)]

end Fits
end Visit
end FccHP.Stack
