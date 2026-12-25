module
public import TriAPX.TurnClock

/-! Locate every socket interval in one of three parts of the walk.
The last part consists of two disjoint repeated groups. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions.Rail
variable {P : Dimensions} (R : Rail P) {f : Bool} {i j : ℕ}

def tick (f : Bool) (i : ℕ) :=
  if i < P.initial f then R.supplyTime i
  else if i < P.stem f then R.u (P.turn f i)
  else R.group f+P.turns.arrival f i

theorem supplyEq (h : i < P.initial f) :
    f = true ∧ i < P.N ∧ R.tick f i = R.supplyTime i := by
  rw [tick,ite_eq_left_iff.mpr (by simp [h])]
  cases f <;> simp [initial] at h ⊢
  exact h

theorem midEq (lo : P.initial f ≤ i) (hi : i < P.stem f) :
    R.tick f i = R.u (P.turn f i) ∧ P.turn f i < P.q ∧
    P.tw (P.turn f i) = P.stripWidth f i := by
  have a := P.ordinary lo hi
  exact ⟨by simp [tick,hi,not_lt.mpr lo],a.1,a.2.2⟩

theorem endEq (lo : P.stem f ≤ i) :
    R.tick f i = R.group f + P.turns.arrival f i := by
  have p : P.initial f ≤ i := le_trans (Nat.le_add_right _ _) lo
  simp [tick,not_lt.mpr lo,not_lt.mpr p]

theorem supplyRange (h : i < P.initial f) :
    0 ≤ R.tick f i ∧ R.tick f i+2*P.stripWidth f i < R.base := by
  obtain ⟨rfl,a,b⟩ := R.supplyEq h
  rw [b]
  have := R.afterAnchor i
  have := R.beforeBase a
  exact ⟨R.start a,by omega⟩

theorem midRange (lo : P.initial f ≤ i) (hi : i < P.stem f) :
    R.base ≤ R.tick f i ∧ R.tick f i+2*P.stripWidth f i < R.cut := by
  obtain ⟨e,l,w⟩ := R.midEq lo hi
  rw [e,←w]
  exact ⟨(R.startTurn _).2,R.turnEnd l⟩

theorem endRange (lo : P.stem f ≤ i) (hi : i < P.count f) :
    R.group f ≤ R.tick f i ∧
    R.tick f i+2*P.stripWidth f i ≤ R.group f+P.turns.duration f := by
  have p : 0 ≤ P.turns.arrival f i ∧
      P.turns.arrival f i+2*P.stripWidth f i ≤ P.turns.duration f :=
    P.turns.window f (P.groupMem.mpr ⟨lo,hi⟩)
  rw [R.endEq lo]
  omega

theorem afterSupply (lo : P.initial f ≤ i) (hi : i < P.count f) :
    R.base ≤ R.tick f i := by
  rcases lt_or_ge i (P.stem f) with h|h
  · exact (R.midRange lo h).1
  exact (R.startTurn P.q).2.trans ((R.finalRange f).2.1.trans (R.endRange h hi).1)

theorem bounds (hi : i < P.count f) :
    0 ≤ R.tick f i ∧ R.tick f i+2*P.stripWidth f i < R.finish := by
  have z : R.base ≤ R.cut := (R.startTurn P.q).2
  have := R.basePos
  have := R.finalRange f
  rcases lt_or_ge i (P.initial f) with h|h
  · have := R.supplyRange h; omega
  rcases lt_or_ge i (P.stem f) with g|g
  · have := R.midRange h g; omega
  have := R.endRange g hi
  omega

theorem ordered (h : i < j) (hi : j < P.count f) :
    R.tick f i + 2*P.stripWidth f i < R.tick f j := by
  rcases lt_or_ge i (P.initial f) with a|a
  · rcases lt_or_ge j (P.initial f) with b|b
    · obtain ⟨rfl,_,e⟩ := R.supplyEq a
      rw [e,(R.supplyEq b).2.2]
      exact ((R.afterAnchor i).1.trans_le (R.afterAnchor i).2).trans (R.beforeNext h)
    exact (R.supplyRange a).2.trans_le (R.afterSupply b hi)
  rcases lt_or_ge i (P.stem f) with c|c
  · rcases lt_or_ge j (P.stem f) with d|d
    · obtain ⟨e,_,w⟩ := R.midEq a c
      rw [e,←w,(R.midEq (a.trans h.le) d).1]
      rcases P.order f a h with t|t
      · exact R.turnEnd (s := P.turn f i) (t := P.turn f j) (by omega)
      exact absurd t.1 (not_le.mpr c)
    exact (R.midRange a c).2.trans_le ((R.finalRange f).2.1.trans (R.endRange d hi).1)
  rw [R.endEq c,R.endEq (c.trans h.le)]
  have := P.groupGap c h
  omega

theorem across (a : i < P.count false) (b : j < P.count true) :
    R.tick false i + 2*P.stripWidth false i < R.tick true j ∨
    R.tick true j + 2*P.stripWidth true j < R.tick false i := by
  have l : P.initial false ≤ i := Nat.zero_le _
  rcases lt_or_ge j (P.initial true) with r|r
  · exact Or.inr ((R.supplyRange r).2.trans_le (R.afterSupply l a))
  rcases lt_or_ge i (P.stem false) with u|u <;>
    rcases lt_or_ge j (P.stem true) with v|v
  · obtain ⟨e,_,w⟩ := R.midEq l u
    obtain ⟨d,_,x⟩ := R.midEq r v
    rw [e,d,←w,←x]
    rcases lt_trichotomy (P.turn false i) (P.turn true j) with h|h|h
    · exact Or.inl (R.turnEnd h)
    · have t := P.turnSide false i
      rw [h,P.turnSide] at t
      contradiction
    exact Or.inr (R.turnEnd h)
  · exact Or.inl ((R.midRange l u).2.trans_le
      ((R.finalRange true).2.1.trans (R.endRange v b).1))
  · exact Or.inr ((R.midRange r v).2.trans_le
      ((R.finalRange false).2.1.trans (R.endRange u a).1))
  exact Or.inl ((R.endRange u a).2.trans_lt (R.crossing.trans_le (R.endRange v b).1))

end TriAPX.Patch.Dimensions.Rail
