module
public import TriAPX.ChooseWalls

/-! With counts and a near-to-far schedule, the assembled word
has the required inventory and final groups. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions
open Slots Finset
variable (P : Dimensions) {I : P.anchors.Insert} {C : P.D.Catalog}

def EndTimes (I : P.anchors.Insert) (cut : ℕ) :=
  ∀ f i (h : i ∈ P.turns.indices f),
    (I.data.pos ⟨f,⟨i,mem_range.mp (P.turns.sub f h)⟩⟩ : ℤ) =
      (cut : ℤ) + (if f then P.turns.cross P.M P.T P.q else 0) + P.turns.arrival f i + 1

def run {cut : ℕ} (t : P.EndTimes I cut) : I.Run P.n P.M P.T P.q where
  G := P.turns
  space := P.spacing.2.2.2
  big := by have := P.room; omega
  rows := P.floorScale.rows
  cut := cut
  times := t

variable (U : I.Disks C)

def book {cut : ℕ} (t : P.EndTimes I cut)
    (early : ∀ x, U.first x + (C.text x).s ≤ cut) : U.FloorData P.n P.M P.m P.T P.q :=
  P.floorData U (P.run t) early

def inventory (count : ∑ h, C.count h = P.N + 95*P.n) :
    U.valid.host.Inventory P.n P.D.bound :=
  U.inventory (q := P.q) P.live P.columns P.counts.2.2.2.2.1 rfl P.anchorsTotal count

theorem hydrophobic (count : ∑ h, C.count h = P.N + 95*P.n) :
    ((hs U.valid.host.word).card : ℤ) ≤ P.frameScale.B₀ ∧
    ceiling U.valid.host.word ≤ upperRate P.D.bound*P.n :=
  ⟨P.hBound (P.inventory U count),(P.inventory U count).linear⟩

theorem colIndex {i : ℕ} (h : i < P.N) : i < P.anchors.n true := by
  change i < P.N + P.singles true + P.g
  omega

theorem lastGap : P.turns.x true = P.R/2+(P.Z+P.outward (P.q+1)) ∧
    P.turns.x false = P.R/2-P.outward P.q := by
  have a (f : Bool) : P.turns.x f = P.socketX f (P.stem f) := by
    unfold Anchors.Turns.x Anchors.Turns.first
    rw [P.stemIndex]
    rfl
  have z : P.delta 0 = 0 := by simp [delta]
  rw [a,a,P.lastSockets true le_rfl,P.lastSockets false le_rfl]
  simp only [Nat.sub_self,z,add_zero,ite_true,Bool.false_eq_true,ite_false,sub_eq_add_neg]
  trivial

end TriAPX.Patch.Dimensions
