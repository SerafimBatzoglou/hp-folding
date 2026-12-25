module
public import TriAPX.SupplyClock

/-! The first q turns carry one copy apiece. On the repeated turns
the spatial pitch and the extra traversal times of earlier copies add. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions
open Finset
variable (P : Dimensions)

def tw (t : ℕ) := P.stripWidth (side t) (P.atTurn t)

theorem ordinary {f : Bool} {i : ℕ} (a : P.initial f ≤ i) (b : i < P.stem f) :
    P.turn f i < P.q ∧ P.atTurn (P.turn f i) = i ∧
    P.tw (P.turn f i) = P.stripWidth f i := by
  have h := P.cover f i a (by unfold count; omega)
  have e : P.atTurn (P.turn f i) = i := by omega
  refine ⟨?_,e,by unfold tw; rw [e,h.2.1]⟩
  have := P.counts
  unfold stem at b
  unfold turn
  cases f <;> simp only [singles,Bool.false_eq_true,ite_false,ite_true] at * <;> omega

theorem groupMem {f : Bool} {i : ℕ} :
    i ∈ P.turns.indices f ↔ P.stem f ≤ i ∧ i < P.count f := by
  rw [Anchors.Turns.indices,mem_Ico,Anchors.Turns.first,P.stemIndex]
  rfl

theorem groupZero (f : Bool) : P.turns.arrival f (P.stem f) = 0 := by
  simp only [Anchors.Turns.arrival,Anchors.Turns.shift,Anchors.Turns.extra,
    Anchors.Turns.first,P.stemIndex,Nat.sub_self,Int.natCast_zero,mul_zero,sub_self,add_zero]

theorem groupGap {f : Bool} {i j : ℕ} (h : P.stem f ≤ i) (lt : i < j) :
    P.turns.arrival f i+2*P.stripWidth f i < P.turns.arrival f j := by
  have e (k : ℕ) : P.turns.shift f k = P.delta (k-P.stem f) := by
    rw [Anchors.Turns.shift,Anchors.Turns.first,P.stemIndex]
    rfl
  have := P.pitch (i := i-P.stem f) (j := j-P.stem f) (by omega)
  have := P.anchors.mono f lt.le
  have := P.widthBound f i
  have := P.room
  unfold Anchors.Turns.arrival Anchors.Turns.extra
  rw [e,e]
  omega

namespace Rail
variable {P} (R : Rail P)

def inc (t : ℕ) := 2*P.tw t+20+R.rowLen t
def u (t : ℕ) := R.base + ∑ j ∈ range t, R.inc j
def rowBase (t : ℕ) := R.u t+2*P.tw t+10
def cut := R.u P.q
def group (f : Bool) := R.cut + if f then P.turns.cross P.M P.T P.q else 0
def finish := R.group true+P.turns.duration true+
  (P.west-P.outward (P.q+1)-P.turns.span true)

theorem rise (t : ℕ) : R.u (t+1) = R.rowBase t + R.rowLen t + 10 := by
  simp only [rowBase,u,sum_range_succ,inc]
  ring

theorem between (t : ℕ) :
    R.u t < R.u t+2*P.tw t ∧ R.u t+2*P.tw t < R.rowBase t ∧
    R.rowBase t ≤ R.rowBase t+R.rowLen t ∧ R.rowBase t+R.rowLen t < R.u (t+1) := by
  have b : 4 ≤ P.tw t := (P.widthBound _ _).1
  have := R.rowMin t
  rw [R.rise]
  unfold rowBase
  omega

theorem increasing : StrictMono R.u := by
  apply strictMono_nat_of_lt_succ
  intro t
  have := R.between t
  omega

theorem startTurn (t : ℕ) : 0 ≤ R.base ∧ R.base ≤ R.u t :=
  ⟨R.basePos,by simpa [u] using R.increasing.monotone (Nat.zero_le t)⟩

theorem turnEnd {s t : ℕ} (h : s < t) : R.u s+2*P.tw s < R.u t := by
  have := R.increasing.monotone (show s+1 ≤ t from h)
  have := R.between s
  omega

theorem left : R.group false = R.cut := by simp [group]

theorem crossing : R.group false + P.turns.duration false < R.group true := by
  have := P.room
  have := (P.turns.positive P.spacing.2.2.2 (by omega : 0 ≤ P.M) P.floorScale.rows).2
  simp [group]
  omega

theorem endAfter : R.group true + P.turns.duration true < R.finish := by
  have := P.turnBound (t := P.q+1) le_rfl
  have := P.turns.short true P.spacing.2.2.2
  have := P.room
  have := P.buffer
  unfold finish
  omega

theorem finalRange (f : Bool) :
    0 ≤ R.cut ∧ R.cut ≤ R.group f ∧ R.group f ≤ R.group f + P.turns.duration f ∧
    R.group f + P.turns.duration f < R.finish := by
  have p : 0 ≤ R.cut := (R.startTurn P.q).1.trans (R.startTurn P.q).2
  have := P.turns.short true P.spacing.2.2.2
  have := P.turns.short false P.spacing.2.2.2
  have := R.left
  have := R.crossing
  have := R.endAfter
  cases f <;> omega

end Rail
end TriAPX.Patch.Dimensions
