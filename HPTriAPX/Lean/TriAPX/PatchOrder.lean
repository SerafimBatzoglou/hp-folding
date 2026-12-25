module
public import TriAPX.PatchBank

/-! Six visits on the third frame. The A and B edges interleave,
with the reverse P-star row on the returning piece of the boundary. -/
@[expose] public section
namespace TriAPX.Patch
open Slots
variable {α : Type} [Fintype α] {B : Triples α} {k : ℕ}

structure Three (B : Triples α) (k : ℕ) where
  A : Bank B k 0
  B' : Bank B k 1
  P : Bank B k 2
  above : P.early.hi.val < A.early.lo.val
  out : A.early.hi.val < B'.early.lo.val
  inside : B'.early.hi.val < A.late.lo.val
  left : A.late.hi.val < P.late.lo.val
  back : P.late.hi.val < B'.late.lo.val

namespace Three
variable (T : Three B k)

theorem cross : T.A.pair.crosses T.B'.pair := by
  have h := T.P.late.width
  have := T.left
  have := T.back
  exact ⟨T.out,T.inside,show T.A.late.hi.val < T.B'.late.lo.val by omega⟩

def frame : Frame B.word k := ⟨T.A.pair,T.B'.pair,.inl T.cross⟩

def X : ℤ := (T.B'.early.lo.val : ℤ) - T.A.early.hi.val
def G : ℤ := (T.A.late.lo.val : ℤ) - T.B'.early.hi.val
def Y₁ : ℤ := (T.P.late.lo.val : ℤ) - T.A.late.hi.val
def Y₂ : ℤ := (T.B'.late.lo.val : ℤ) - T.P.late.hi.val

theorem extent : T.frame.start = T.A.early.lo.val ∧
    T.frame.finish = T.B'.late.hi.val ∧ T.frame.slit = T.A.late.lo.val := by
  have h : T.A.late.hi.val < T.B'.late.lo.val := T.cross.2.2
  have := T.A.late.width
  have := T.B'.late.width
  refine ⟨rfl,?_,?_⟩
  · change max T.A.late.hi.val T.B'.late.hi.val = _
    omega
  change min T.A.late.lo.val T.B'.late.lo.val = _
  omega

theorem volume : (T.frame.volume : ℤ) = T.G-1 := by
  rw [Frame.volume,T.extent.2.2]
  change ((T.A.late.lo.val-T.B'.early.hi.val-1 : ℕ) : ℤ) = _
  have := T.inside
  unfold G
  omega

theorem perimeter : (T.frame.perimeter : ℤ) = T.X+T.Y₁+T.Y₂+
    2*((text 0 k).s : ℤ)+2*((text 1 k).s : ℤ)+(text 2 k).s+2 := by
  rw [Frame.perimeter,T.extent.1,T.extent.2.1,T.extent.2.2]
  change (((T.B'.early.hi.val-T.A.early.lo.val)+(T.B'.late.hi.val-T.A.late.lo.val)+2 : ℕ) : ℤ) = _
  have := T.A.early.width
  have := T.B'.early.width
  have := T.A.late.width
  have := T.P.late.width
  have := T.B'.late.width
  have := T.left
  have := T.back
  have := T.out
  unfold X Y₁ Y₂
  omega

variable {S : GuardScale k} (F : S.Front B) (approach : F.second.I.hi.val < T.P.early.lo.val)

def last : F.Last where
  frame := T.frame
  patch := T.P.pair
  approach := approach
  lead := T.above
  left := T.left
  right := T.back

end Three
end TriAPX.Patch
