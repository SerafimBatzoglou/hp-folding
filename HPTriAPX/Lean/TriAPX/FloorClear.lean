module
public import TriAPX.FloorWalk

/-! The floor meets no ordinary row, even where the last ordinary
row returns to the same group. It also avoids all gate paths. -/
@[expose] public section
namespace TriAPX.Patch
namespace Dimensions.Lane
variable {P : Dimensions} (r : Lane P)

theorem xCoord (f : Bool) : r.x f =
    if f then P.Z+P.outward (r.turnAt f) else -P.outward (r.turnAt f) := by
  have p := P.turnX_eq ((r.sides f).2.trans (Nat.le_succ _))
  unfold turnX at p
  rw [(r.sides f).1] at p
  exact p

private theorem closer {x a b t m : ℤ} (p : x-a ≤ t) (u : t ≤ m) (v : 10 ≤ m)
    (g : a+20*m ≤ b) : x < b-10 := by omega

theorem tenM : 10 ≤ P.M :=
  P.room.1.trans (P.buffer.2.1.trans (P.buffer.2.2.1.trans P.buffer.2.2.2.2))

private theorem inner {x s : ℤ} (p : 0 ≤ s) : -x-s-10 < -x+10 := by omega

private theorem outer {x b s : ℤ} (p : 0 ≤ s) (e : -x < b-10) : -b-s-10 < x := by omega

private theorem flip {x a t : ℤ} (p : -t ≤ x- -a) : -x-a ≤ t := by omega

theorem leftCase : (r.turnAt false = P.q ∧ r.forward = true) ∨
    r.turnAt false+2 ≤ P.q := by
  have p := r.sides false
  simp only [side,decide_eq_false_iff_not] at p
  have := r.valid
  have := P.counts
  cases e : r.forward <;> simp [turnAt,e] at p ⊢ <;> omega

theorem westCoordinate : r.x false = -P.outward (r.turnAt false) := by
  simpa only [Bool.false_eq_true,ite_false] using r.xCoord false

theorem commonLeft (e : r.turnAt false = P.q) (f : r.forward = true) :
    r.left = -P.outward P.q+10 := by
  have t := r.westCoordinate
  have a : r.left = r.x false+10 := by unfold left; rw [ite_eq_left f]
  have b := t.trans (congrArg (fun k => -P.outward k) e)
  exact a.trans (congrArg (· + 10) b)

theorem floorLeft : P.floorL < r.left := by
  have t := r.westCoordinate
  have a := P.turns.short false P.spacing.2.2.2
  rcases r.leftCase with ⟨e,f⟩|h
  · exact lt_of_lt_of_eq (inner (x := P.outward P.q) a.2.1) (r.commonLeft e f).symm
  have p := abs_le.mp r.feet.1
  rw [t] at p
  exact outer (x := r.left) (b := P.outward P.q) a.2.1
    (closer (flip p.1) P.buffer.2.2.2.2 (tenM (P := P)) (P.turnGap h))

theorem floorRight : r.right < P.floorR := by
  have h : r.turnAt true+2 ≤ P.q+1 := by
    have p := r.sides true
    simp only [side,decide_eq_true_eq] at p
    have := P.counts
    omega
  have t : r.x true = P.Z+P.outward (r.turnAt true) := by
    simpa only [ite_true] using r.xCoord true
  have p := abs_le.mp r.feet.2
  rw [t] at p
  exact closer p.2 P.buffer.2.2.2.2 tenM (by rw [add_assoc]; exact add_le_add le_rfl (P.turnGap h))

theorem aboveFloor : P.floorY < P.height r.i := by
  have t := (P.stacked (j := P.q+1) (Nat.lt_succ_of_le r.valid.2)).1
  have := P.layerFit.1
  unfold floorY
  omega

end Dimensions.Lane

namespace Single
variable (A : Single) (a : Assignment A.v) {z : Site}

theorem floorRow (m : A.P.floorPath.visits z) (t : Fin A.P.q)
    (n : (A.rowRun a t).visits z) : False := by
  have u := (A.assignment a t).box ((A.assignment a t).walkSites.mp n)
  rcases A.P.floorParts m with p|p|p
  · exact (A.rows t).r.floorLeft.not_ge (u.1.trans_eq p.1)
  · exact (A.rows t).r.aboveFloor.not_ge (u.2.2.2.1.trans_eq p.2.2)
  have := (A.rows t).r.floorRight
  omega

theorem floorSupply (m : A.P.floorPath.visits z) (i : Fin A.P.N)
    (n : (A.supplyRun a i).visits z) : False := by
  have := abs_le.mp (A.supplyBox a i n).1
  have := A.P.gateBounds i.isLt
  have := A.P.room
  have := A.P.floorRoom.2.1
  have := A.P.floorRoom.2.2.1
  rcases A.P.floorParts m with p|p|p
  · omega
  · exact A.clearLow a i (p.2.2.trans_le A.P.floorRoom.2.2.2.2.2.2) n
  omega

end Single
end TriAPX.Patch
