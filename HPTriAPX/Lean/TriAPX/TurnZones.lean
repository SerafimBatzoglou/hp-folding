module
public import TriAPX.LeadSites

/-! Every turn and its two upper lead segments lie within 2M
of the first socket. No two such neighborhoods overlap. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions
variable (P : Dimensions) {t u : ℕ} {z : Site} {x : ℤ}

def nearTurn (t : ℕ) (x : ℤ) := |x-P.turnX t| < 2*P.M

theorem bandSmall (t : ℕ) :
    0 ≤ P.bandWidth t ∧ P.bandWidth t+10 ≤ P.M := by
  rw [bandWidth]
  split
  · have := P.room
    have h : 4 ≤ P.tw t ∧ P.tw t ≤ P.E := P.widthBound _ _
    omega
  have := P.turns.short (side t) P.spacing.2.2.2
  have := P.threshold
  omega

theorem byTurn (h : t ≤ P.q+1) (m : (P.turnPath t).visits z) : P.nearTurn t z.1 := by
  have g := P.turnBox h m
  have := P.bandSmall t
  have := P.threshold
  simp only [turnPos,orderX] at g
  rw [nearTurn,abs_lt]
  split_ifs at g <;> omega

theorem byInner (y : -P.T ≤ z.2) (p : byFoot z (P.innerFoot t)) : P.nearTurn t z.1 := by
  have := P.threshold
  rw [byFoot,abs_le,innerFoot] at p
  rw [nearTurn,abs_lt]
  split_ifs at p <;> omega

theorem byOuter (y : -P.T ≤ z.2) (p : byFoot z (P.outerFoot t)) : P.nearTurn t z.1 := by
  have := P.threshold
  have := P.bandSmall t
  rw [byFoot,abs_le,outerFoot] at p
  rw [nearTurn,abs_lt]
  split_ifs at p <;> omega

theorem zoneBounds (h : t ≤ P.q+1) (m : P.nearTurn t x) :
    -P.west < x ∧ x < P.east ∧ (x < -28*P.M ∨ P.Z+28*P.M < x) := by
  have := P.threshold
  have := P.distances.2.1
  have := P.turnBound h
  rw [nearTurn,abs_lt,P.turnX_eq h] at m
  unfold east
  split_ifs at m <;> omega

theorem distinctZones (g : t < u) (b : u ≤ P.q+1)
    (p : P.nearTurn t x) (r : P.nearTurn u x) : False := by
  have a := g.le.trans b
  have := P.turnBound a
  have := P.turnBound b
  have := P.threshold
  have := P.distances.2.1
  have c : side t = side u → P.outward t+20*P.M ≤ P.outward u := by
    intro e
    apply P.turnGap
    simp only [side,decide_eq_decide] at e
    omega
  rw [nearTurn,abs_lt,P.turnX_eq a] at p
  rw [nearTurn,abs_lt,P.turnX_eq b] at r
  cases e : side t <;> cases d : side u <;>
    simp only [e,d,Bool.false_eq_true,Bool.true_eq_false,ite_false,ite_true,
      false_implies,true_implies] at p r c <;> omega

theorem uniqueZone (a : t ≤ P.q+1) (b : u ≤ P.q+1)
    (p : P.nearTurn t x) (r : P.nearTurn u x) : t = u := by
  rcases lt_trichotomy t u with h|h|h
  · exact (P.distinctZones h b p r).elim
  · exact h
  exact (P.distinctZones h a r p).elim

theorem turnsApart (a : t ≤ P.q+1) (b : u ≤ P.q+1)
    (m : (P.turnPath t).visits z) (n : (P.turnPath u).visits z) : t = u :=
  P.uniqueZone a b (P.byTurn a m) (P.byTurn b n)

end TriAPX.Patch.Dimensions
