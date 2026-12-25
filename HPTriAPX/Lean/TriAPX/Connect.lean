module
public import TriAPX.LongClock

/-! Join two disjoint integer-time paths by a single lattice edge. -/
@[expose] public section
namespace TriAPX.Route
variable (A B : Route)

structure Follows : Prop where
  step : Adj A.finish B.start
  separate : ∀ z, A.visits z → B.visits z → False

def connect (h : A.Follows B) : Route where
  len := A.len+1+B.len
  atTime i := if i ≤ A.len then A.atTime i else B.atTime (i-(A.len+1))
  nonneg := by have := A.nonneg; have := B.nonneg; omega
  step i l r := by
    rcases lt_trichotomy i A.len with a|a|a
    · rw [ite_eq_left a.le,ite_eq_left (by omega)]
      exact A.step i l a
    · subst i
      rw [ite_eq_left le_rfl,ite_eq_right (by omega),sub_self]
      exact h.step
    rw [ite_eq_right a.not_ge,ite_eq_right (by omega),show i+1-(A.len+1) = i-(A.len+1)+1 by omega]
    exact B.step _ (by omega) (by omega)
  simple i l r j u v e := by
    split_ifs at e
    · exact A.simple _ l (by omega) _ u (by omega) e
    · exact (h.separate _ ⟨i,l,by omega,e⟩ ⟨j-(A.len+1),by omega,by omega,rfl⟩).elim
    · exact (h.separate _ ⟨j,u,by omega,e.symm⟩ ⟨i-(A.len+1),by omega,by omega,rfl⟩).elim
    have := B.simple (i-(A.len+1)) (by omega) (by omega) (j-(A.len+1)) (by omega) (by omega) e
    omega

variable (h : A.Follows B)

theorem connect_left {i : ℤ} (hi : i ≤ A.len) :
    (A.connect B h).atTime i = A.atTime i := ite_eq_left hi

theorem connect_right {i : ℤ} (hi : 0 ≤ i) :
    (A.connect B h).atTime (A.len+1+i) = B.atTime i := by
  change (if A.len+1+i ≤ A.len then _ else _) = _
  rw [ite_eq_right (by omega),add_sub_cancel_left]

theorem connect_start : (A.connect B h).start = A.start := A.connect_left B h A.nonneg
theorem connect_finish : (A.connect B h).finish = B.finish := A.connect_right B h B.nonneg

theorem connect_visits (z : Site) :
    (A.connect B h).visits z ↔ A.visits z ∨ B.visits z := by
  constructor
  · rintro ⟨i,l,r,e⟩
    change i ≤ A.len+1+B.len at r
    by_cases a : i ≤ A.len
    · exact Or.inl ⟨_,l,a,(A.connect_left B h a).symm.trans e⟩
    exact Or.inr ⟨i-(A.len+1),by omega,by omega,(ite_eq_right a).symm.trans e⟩
  rintro (⟨i,l,r,e⟩|⟨i,l,r,e⟩)
  · exact ⟨_,l,show i ≤ A.len+1+B.len by have := B.nonneg; omega,(A.connect_left B h r).trans e⟩
  exact ⟨A.len+1+i,by have := A.nonneg; omega,show A.len+1+i ≤ A.len+1+B.len by omega,
    (A.connect_right B h l).trans e⟩

end TriAPX.Route
