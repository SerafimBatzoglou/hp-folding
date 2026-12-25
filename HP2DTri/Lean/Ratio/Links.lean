module
public import Ratio.Band

/-! The network identifies the parent selected for every shorter
suffix and flag. The active part of a layer can change size. -/
@[expose] public section
namespace Ratio.Band
open Lanes

structure Links where
  child : Level
  parent : Level
  fresh : Bool
  net : Flag → Net

namespace Links
variable (L : Links)

def owner (k : Flag) (y : ℕ) := source (L.net k) y
def mask (x : ℕ) := fill x 1023
def sent (k : Flag) (v : ℕ) := Lanes.route (L.net k) v &&& mask L.child.count

def check (k : Flag) :=
  network width (L.net k) &&
    Nat.beq (L.sent k (mask L.parent.count)) (mask L.child.count) &&
    Nat.beq (L.sent k L.parent.tags) (if tag [k] then mask L.child.count else 0)

def fee : Flag → ℕ
  | .zero => choose L.child.tags (fill width 4) (fill width 3)
  | .short => fill width (if L.fresh then 3 else 4)
  | .long => fill width (if L.fresh then 2 else 3)

def due (i : ℕ) (k : Flag) := Lanes.route (L.net k) (L.parent.read i) + L.fee k

structure Routed : Prop where
  old : L.child.Valid
  new : L.parent.Valid
  links : ∀ k, L.check k

variable {L} (r : L.Routed)
include r

theorem Routed.ok (k : Flag) : network width (L.net k) :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (r.links k)).1).1

theorem Routed.sent {y : ℕ} (hy : y < L.child.count) (k : Flag) (v : ℕ) :
    get (L.sent k v) y = get v (L.owner k y) := by
  rw [Links.sent,get_and,mask,get_fill (by decide) _ _ hy,ones]
  exact (network_ok (r.ok k) v y (hy.trans_le r.old.small)).2

theorem Routed.parent_slot {y : ℕ} (hy : y < L.child.count) (k : Flag) :
    L.owner k y < L.parent.count ∧ L.parent.pos (L.owner k y) = tag [k] := by
  have p := r.links k
  simp only [check,Bool.and_eq_true,Nat.beq_eq] at p
  have first := r.sent hy k (mask L.parent.count)
  have last := r.sent hy k L.parent.tags
  rw [p.1.2,mask,get_fill (by decide) _ y hy] at first
  rw [p.2] at last
  constructor
  · by_contra! g
    rw [mask,outside (by decide) g] at first
    contradiction
  · rw [Level.pos,← last]
    split
    · next e => rw [mask,get_fill (by decide) _ y hy,e]; rfl
    · next e => simp [Lanes.get,e]

theorem Routed.cost (k : Flag) {y : ℕ} (hy : y < L.child.count) :
    (get (L.fee k) y : ℤ) =
      price k (L.child.pos y) - if L.fresh then left [k] else 0 := by
  have b := hy.trans_le r.old.small
  cases k with
  | zero =>
    rw [fee,get_choose r.old.uniform _ _ y b,get_fill (by decide) _ _ b,
      get_fill (by decide) _ _ b]
    rcases solid_bit r.old.uniform _ b with h|h <;> cases e : L.fresh <;>
      simp [Level.pos,h,price,left,tag]
  | short => cases e : L.fresh <;> rw [fee,e,get_fill (by decide) _ _ b] <;> rfl
  | long => cases e : L.fresh <;> rw [fee,e,get_fill (by decide) _ _ b] <;> rfl

theorem Routed.fee_bound (k : Flag) : Bounded width (L.fee k) 4 := by
  intro i hi
  cases k with
  | zero =>
    rw [fee,get_choose r.old.uniform _ _ i hi,get_fill (by decide) _ _ hi,
      get_fill (by decide) _ _ hi]
    split <;> decide
  | short => rw [fee,get_fill (by split <;> decide) _ _ hi];split <;> decide
  | long => rw [fee,get_fill (by split <;> decide) _ _ hi];split <;> decide

theorem Routed.sum (k : Flag) (i : ℕ) {y : ℕ} (hy : y < width) :
    get (L.due i k) y = get (L.parent.read i) (L.owner k y) + get (L.fee k) y := by
  rw [due,get_add (n := width) _ y hy,(network_ok (r.ok k) _ _ hy).2,owner]
  intro j hj
  have := routed_bound (r.ok k) (r.new.bounded i) j hj
  have := r.fee_bound k j hj
  omega

theorem Routed.bound (k : Flag) (i : ℕ) : Bounded width (L.due i k) 511 := by
  intro j hj
  rw [r.sum k i hj]
  have := r.new.bounded i _ (network_ok (r.ok k) 0 j hj).1
  have := r.fee_bound k j hj
  unfold owner
  omega

end Links
end Ratio.Band
