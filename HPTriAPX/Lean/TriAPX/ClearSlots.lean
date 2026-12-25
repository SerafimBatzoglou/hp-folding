module
public import TriAPX.CopyClock

/-! A disk occupying a gate interval or contained in an ordinary row
is clear of every anchor marker and is finished by the floor cut. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions.Rail
variable {P : Dimensions} (R : Rail P) {f : Bool} {i j t : ℕ} {a b : ℤ}

def Slot (a b : ℤ) : Prop :=
  (∃ i, i < P.N ∧ a = R.enter i ∧ b = R.enter i+R.gateLen i) ∨
  ∃ t, t < P.q ∧ R.rowBase t ≤ a ∧ b ≤ R.rowBase t+R.rowLen t

theorem rowRange (h : t < P.q) :
    R.base < R.rowBase t ∧ R.rowBase t+R.rowLen t < R.cut := by
  have := R.between t
  have := R.startTurn t
  have k : R.u (t+1) ≤ R.cut := R.increasing.monotone h
  omega

theorem rowOrder (h : i < j) : R.rowBase i+R.rowLen i < R.rowBase j := by
  have := R.increasing.monotone (show i+1 ≤ j from h)
  have := R.between i
  have := R.between j
  omega

theorem gateOrder (h : i < j) : R.enter i+R.gateLen i < R.enter j := by
  have := R.beforeNext h
  have := R.afterAnchor j
  have := P.widthBound true j
  omega

theorem slotRange (s : R.Slot a b) : 0 ≤ a ∧ b ≤ R.cut := by
  have p : R.base ≤ R.cut := (R.startTurn _).2
  rcases s with ⟨k,h,x₁,x₂⟩|⟨k,h,l,u⟩
  · rw [x₁,x₂]
    have := R.start h
    have := P.widthBound true k
    have := R.afterAnchor k
    exact ⟨by omega,(R.beforeBase h).le.trans p⟩
  have := R.rowRange h
  have := R.basePos
  omega

theorem gateClear (hi : i < P.count f) (h : j < P.N) :
    R.tick f i+2*P.stripWidth f i ≤ R.enter j ∨ R.enter j+R.gateLen j ≤ R.tick f i := by
  rcases lt_or_ge i (P.initial f) with k|k
  · obtain ⟨rfl,_,e⟩ := R.supplyEq k
    rw [e]
    rcases lt_trichotomy i j with lt|eq|gt
    · exact Or.inl (((R.afterAnchor i).1.le.trans (R.afterAnchor i).2).trans (R.gateOrder lt).le)
    · subst i; exact Or.inl (R.afterAnchor j).1.le
    exact Or.inr (R.beforeNext gt).le
  exact Or.inr ((R.beforeBase h).le.trans (R.afterSupply k hi))

theorem rowClear (hi : i < P.count f) (h : t < P.q) :
    R.tick f i+2*P.stripWidth f i ≤ R.rowBase t ∨ R.rowBase t+R.rowLen t ≤ R.tick f i := by
  rcases lt_or_ge i (P.initial f) with k|k
  · exact Or.inl ((R.supplyRange k).2.trans (R.rowRange h).1).le
  rcases lt_or_ge i (P.stem f) with y|y
  · obtain ⟨e,_,w⟩ := R.midEq k y
    rw [e,←w]
    rcases le_or_gt (P.turn f i) t with le|gt
    · exact Or.inl ((R.between _).2.1.le.trans (by
        rcases le.eq_or_lt with eq|lt
        · rw [eq]
        exact (R.between _).2.2.1.trans (R.rowOrder lt).le))
    exact Or.inr ((R.between t).2.2.2.le.trans (R.increasing.monotone gt))
  exact Or.inr ((R.rowRange h).2.le.trans ((R.finalRange f).2.1.trans (R.endRange y hi).1))

theorem clear (s : R.Slot a b) (x : P.anchors.Key) :
    (R.J.data.pos x : ℤ)+4*R.J.data.tag x+6 < a ∨ b < (R.J.data.pos x : ℤ) := by
  have d : R.tick x.1 x.2+2*P.stripWidth x.1 x.2 ≤ a ∨ b ≤ R.tick x.1 x.2 := by
    rcases s with ⟨k,h,x₁,x₂⟩|⟨k,h,l,u⟩
    · rw [x₁,x₂]
      exact R.gateClear (f := x.1) (i := x.2) x.2.isLt h
    exact (R.rowClear (f := x.1) (i := x.2) x.2.isLt h).imp (·.trans l) (u.trans ·)
  change (R.mark x : ℤ)+4*P.anchors.tag x+6 < a ∨ b < (R.mark x : ℤ)
  have := R.readMark x
  omega

end TriAPX.Patch.Dimensions.Rail
