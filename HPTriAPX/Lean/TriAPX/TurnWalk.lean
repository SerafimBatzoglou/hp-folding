module
public import TriAPX.TurnMarkers

/-! The physical turns, in order of traversal from the slit.
These use the actual markers and their times in the generated insert. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions
variable (P : Dimensions) {t i : ℕ} {f : Bool}

def turnPath (t : ℕ) := (P.turnGroup t).path false
def turnPos (t : ℕ) := orderX (side t) (P.turnX t)

theorem turnLen (t : ℕ) : (P.turnPath t).len = P.bandTime t+20 := by
  rw [turnPath,Group.pathLen,(P.groupSpan t).2]

theorem turnEnds (h : t ≤ P.q+1) :
    (P.turnPath t).start = (P.innerFoot t,-1) ∧
    (P.turnPath t).finish = (P.outerFoot t,-1) := by
  have e := (P.turnGroup t).pathEnds false
  rw [P.groupX h,P.groupSide,(P.groupSpan t).1] at e
  cases s : side t <;> simp only [innerFoot,outerFoot,orderX,s,wallY,Bool.false_eq_true,
    ite_false,ite_true,neg_sub,neg_add,neg_neg] at e ⊢
  · rw [turnPath,e.1,e.2]
    simp [Prod.mk.injEq]; omega
  exact e

theorem turnBox (h : t ≤ P.q+1) {z : Site} (m : (P.turnPath t).visits z) :
    P.turnPos t-10 ≤ orderX (side t) z.1 ∧
    orderX (side t) z.1 ≤ P.turnPos t+P.bandWidth t+10 ∧
    (-2 ≤ z.2 ∧ z.2 ≤ -1) ∧
    (z.2 ≠ -1 → P.turnPos t ≤ orderX (side t) z.1 ∧
      orderX (side t) z.1 ≤ P.turnPos t+P.bandWidth t) := by
  have u := (P.turnGroup t).pathBox false m
  rw [P.groupX h,P.groupSide,(P.groupSpan t).1] at u
  exact u

theorem turnAtIndex (a : P.initial f ≤ i) (b : i < P.count f) :
    let G := P.turnGroup (P.turn f i)
    G.f = f ∧ G.first+(i-P.stem f) = i ∧ i-P.stem f < G.n := by
  have e := P.cover f i a b
  simp only [P.groupSide,P.groupFirst e.1,P.groupCount,e.2.1,e.2.2.1,e.2.2.2]
  trivial

namespace Rail
variable {P} (R : Rail P)

def turnStart (t : ℕ) := R.turnTime t-10

theorem afterTurn (t : ℕ) : R.turnStart t+(P.turnPath t).len = R.legTime t := by
  rw [turnStart,P.turnLen,legTime]
  ring

theorem afterLeg (h : t ≤ P.q) : R.legTime t+R.legLen t = R.turnStart (t+1) := by
  rw [turnStart,R.legStep h,add_sub_cancel_right]

theorem turnRead (a : P.initial f ≤ i) (b : i < P.count f) {s : ℤ} (l : 0 ≤ s)
    (r : s ≤ Strip.steps (markLabel P.count f i)) :
    let t := P.turn f i
    let u := R.tick f i-R.turnStart t+s
    0 ≤ u ∧ u ≤ (P.turnPath t).len ∧ (P.turnPath t).atTime u = P.markAt f false i s := by
  obtain ⟨p,q,h⟩ := P.turnAtIndex a b
  have v := (P.turnGroup (P.turn f i)).pathTrace false h l
  have w := (P.turnGroup (P.turn f i)).pathWindow false h l
  rw [p,q] at v w
  have e : R.tick f i-R.turnStart (P.turn f i)+s =
      10+(P.turnGroup (P.turn f i)).arrival (i-P.stem f)+s := by
    rw [R.markerTime a,turnStart]
    ring
  dsimp only
  rw [e]
  exact ⟨(w r).1,(w r).2,v r⟩

end Rail
end TriAPX.Patch.Dimensions
