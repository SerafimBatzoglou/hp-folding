module
public import TriAPX.SupplySpace

/-! Produce both synchronized lists and their final groups directly
from counts. Coordinates of the first sockets include the frame shift. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions
open Slots
variable (P : Dimensions)

def socketX (f : Bool) (i : ℕ) := P.R/2 + P.relative f i

theorem translate {f : Bool} {k l r m x w : ℤ}
    (b : if f then 2*k ≤ x ∧ x+w ≤ r else -l ≤ x-w ∧ x ≤ -2*k) :
    if f then m+2*k ≤ m+x ∧ m+x+w ≤ m+r else m-l ≤ m+x-w ∧ m+x ≤ m-2*k := by
  split_ifs at * <;> omega

theorem spacingShift {f : Bool} {e m x y : ℤ}
    (b : 200*e ≤ if f then y-x else x-y) :
    200*e ≤ if f then m+y-(m+x) else m+x-(m+y) := by
  split_ifs at * <;> omega

def anchors : Anchors P.frameScale where
  W := P.window
  n := P.count
  x := P.socketX
  bounds f _ h := translate (m := P.R/2) (P.bounds f h)
  spaced f _ _ a b := spacingShift (m := P.R/2) (P.spaced f a b)
  capacity := P.capacity

theorem supplySocket {i : ℕ} (h : i < P.N) :
    P.anchors.x true i + P.anchors.width true i = P.R/2 + P.gate i-P.port-20 := by
  change P.socketX true i + P.stripWidth true i = _
  simp only [socketX,relative,ite_true,h,supply]
  omega

theorem turnSocket {t j : ℕ} (h : t ≤ P.q+1) (a : j < P.copies t) :
    P.anchors.x (side t) (P.atTurn t+j) = P.R/2 +
      if side t then P.Z + (P.outward t + P.delta j) else -(P.outward t + P.delta j) := by
  obtain ⟨u,_,r,b⟩ := P.index h a
  change P.R/2 + P.relative _ _ = _
  cases e : side t
  · rw [e] at r b
    simp only [relative,Bool.false_eq_true,ite_false,reach,r,b]
  rw [e] at u r b
  change P.N ≤ _ at u
  simp only [relative,ite_true,ite_eq_right (not_lt.mpr u),reach,r,b]

theorem stemIndex (f : Bool) : P.anchors.n f-P.g = P.stem f := by
  change P.stem f + P.g - P.g = _
  omega

theorem lastSockets (f : Bool) {i : ℕ} (h : P.stem f ≤ i) :
    P.socketX f i = P.R/2 +
      if f then P.Z+(P.outward (P.q+1)+P.delta (i-P.stem f))
      else -(P.outward P.q+P.delta (i-P.stem f)) := by
  have e := P.final f h
  cases f
  · simp only [socketX,relative,Bool.false_eq_true,ite_false,reach,e]
  have u : P.N ≤ i := le_trans (show P.N ≤ P.stem true from Nat.le_add_right _ _) h
  simp only [socketX,relative,ite_true,ite_eq_right (not_lt.mpr u),reach,e]

theorem turns : P.anchors.Turns P.g where
  pos := P.counts.1
  fits f := Nat.le_add_left P.g (P.stem f)
  spaced f i h _ := by
    rw [P.stemIndex] at h ⊢
    change (if f then P.socketX f i-P.socketX f (P.stem f)
      else P.socketX f (P.stem f)-P.socketX f i) =
      P.delta (i-P.stem f)
    rw [P.lastSockets f h,P.lastSockets f le_rfl]
    have : P.delta 0 = 0 := by simp [delta]
    rw [Nat.sub_self,this]
    split_ifs <;> omega

end TriAPX.Patch.Dimensions
