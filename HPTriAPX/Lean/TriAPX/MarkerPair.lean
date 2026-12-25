module
public import TriAPX.RoofMarkers

/-! Locate both visits of every anchor, including their external
sockets, on the two clocks of the generated insert. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions
variable (P : Dimensions)

theorem initialSide {f : Bool} {i : ℕ} (h : i < P.initial f) :
    f = true ∧ i < P.N := by
  cases f <;> simp [initial] at h ⊢
  exact h

def lowerPiece (f : Bool) (i : ℕ) :=
  if h : i < P.initial f then P.supplyMark ⟨i,(P.initialSide h).2⟩
  else P.turnPath (P.turn f i)

namespace Rail
variable {P} (R : Rail P)

def lowerStart (f : Bool) (i : ℕ) :=
  if i < P.initial f then R.supplyTime i-10 else R.turnStart (P.turn f i)

theorem lowerRead {f : Bool} {i : ℕ} (b : i < P.count f) {s : ℤ} (l : 0 ≤ s)
    (r : s ≤ Strip.steps (markLabel P.count f i)) :
    let u := R.tick f i-R.lowerStart f i+s
    0 ≤ u ∧ u ≤ (P.lowerPiece f i).len ∧
      (P.lowerPiece f i).atTime u = P.markAt f false i s := by
  dsimp only
  by_cases h : i < P.initial f
  · obtain ⟨rfl,g,e⟩ := R.supplyEq h
    rw [lowerPiece,dite_eq_left h,lowerStart,ite_eq_left h,e,sub_sub_cancel]
    exact P.supplyTrace ⟨i,g⟩ l r
  rw [lowerPiece,dite_eq_right h,lowerStart,ite_eq_right h]
  exact R.turnRead (le_of_not_gt h) b l r

theorem pairedRead (a : P.anchors.Key) {s : ℤ} (l : 0 ≤ s)
    (r : s ≤ Strip.steps (P.anchors.tag a)) :
    let u := (R.J.data.pos a : ℤ)-1-R.lowerStart a.1 a.2+s
    let v := (P.anchors.start R.J.data.s a : ℤ)-1-P.roofStart a.1 R.J.data.s+s
    (0 ≤ u ∧ u ≤ (P.lowerPiece a.1 a.2).len ∧
      (P.lowerPiece a.1 a.2).atTime u = P.markAt a.1 false a.2 s) ∧
    (0 ≤ v ∧ v ≤ (P.roofLine a.1).len ∧
      (P.roofLine a.1).atTime v = P.markAt a.1 true a.2 s) := by
  dsimp only
  rw [R.reading,(P.anchors.window R.J.data.s a).1,add_sub_cancel_right,add_sub_cancel_right]
  exact ⟨R.lowerRead (f := a.1) (i := a.2) a.2.isLt l r,
    P.roofRead a.1 R.J.data.s (i := a.2) a.2.isLt l r⟩

end Rail
end TriAPX.Patch.Dimensions
