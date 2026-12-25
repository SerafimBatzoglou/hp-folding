module
public import TriAPX.SupplyMarkers

/-! Traverse both wall lists on the upper row, still in coordinates
relative to the slit. Their schedule already includes all marker delays. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions
variable (P : Dimensions) (f : Bool) (s : ℕ)

def roofGroup : P.Group :=
  ⟨f,0,P.count f,lt_of_le_of_lt (Nat.zero_le _) (P.initialLt f),by simp⟩
def roofLine := (P.roofGroup f).path true
def roofStart := P.anchors.time s f 0-10

theorem roofLoc (i : ℕ) : (P.roofGroup f).loc i = orderX f (P.relative f i) := by
  simp only [Group.loc,Group.x,roofGroup,zero_add]

theorem roofExtra (i : ℕ) : (P.roofGroup f).extra i = P.anchors.delay f i := by
  have e : P.anchors.delay f 0 = 0 := by simp [Anchors.delay]
  simp only [Group.extra,roofGroup,zero_add,e,sub_zero]

theorem roofClock (i : ℕ) :
    P.anchors.time s f i - P.roofStart f s = 10+(P.roofGroup f).arrival i := by
  have z : P.anchors.delay f 0 = 0 := by simp [Anchors.delay]
  have e (k : ℕ) : P.anchors.x f k = P.R/2+P.relative f k := rfl
  rw [roofStart,Anchors.time,Anchors.time,e,e,z,Group.arrival,P.roofLoc,P.roofLoc,P.roofExtra]
  unfold orderX
  split_ifs <;> ring

theorem roofRead {i : ℕ} (h : i < P.count f) {t : ℤ} (l : 0 ≤ t)
    (r : t ≤ Strip.steps (markLabel P.count f i)) :
    let u := P.anchors.time s f i - P.roofStart f s + t
    0 ≤ u ∧ u ≤ (P.roofLine f).len ∧ (P.roofLine f).atTime u = P.markAt f true i t := by
  have p : i < (P.roofGroup f).n := h
  have a := (P.roofGroup f).pathWindow true p l
  have b := (P.roofGroup f).pathTrace true p l
  have g : (P.roofGroup f).first+i = i := Nat.zero_add _
  have e : (P.roofGroup f).f = f := rfl
  rw [g,e] at a b
  dsimp only
  rw [P.roofClock]
  exact ⟨(a r).1,(a r).2,b r⟩

theorem roofLen :
    (P.roofLine f).len = (P.roofGroup f).span+P.anchors.total f+20 := by
  rw [roofLine,Group.pathLen,Group.duration,P.roofExtra]
  rfl

end TriAPX.Patch.Dimensions
