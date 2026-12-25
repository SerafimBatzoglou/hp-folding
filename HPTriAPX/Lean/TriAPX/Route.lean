module
public import TriAPX.JoinOrder

/-! Integer-time pieces of a positive drawing. Values outside the
closed time interval are ignored, including when composing routes. -/
@[expose] public section
namespace TriAPX

structure Route where
  len : ℤ
  atTime : ℤ → Site
  nonneg : 0 ≤ len
  step : ∀ i, 0 ≤ i → i < len → Adj (atTime i) (atTime (i+1))
  simple : ∀ i, 0 ≤ i → i ≤ len → ∀ j, 0 ≤ j → j ≤ len → atTime i = atTime j → i = j

namespace Route
variable (A B : Route)

def start := A.atTime 0
def finish := A.atTime A.len
def visits (z : Site) := ∃ t, 0 ≤ t ∧ t ≤ A.len ∧ A.atTime t = z

def reverse : Route where
  len := A.len
  atTime i := A.atTime (A.len-i)
  nonneg := A.nonneg
  step i l r := by
    have a := A.step (A.len-(i+1)) (by omega) (by omega)
    rw [show A.len-(i+1)+1 = A.len-i by omega] at a
    exact a.symm
  simple i l r j a b h := by
    have := A.simple _ (by omega) (by omega) _ (by omega) (by omega) h
    omega

theorem reverse_start : A.reverse.start = A.finish := by simp [reverse,start,finish]
theorem reverse_finish : A.reverse.finish = A.start := by simp [reverse,start,finish]

theorem reverse_visits (z : Site) : A.reverse.visits z ↔ A.visits z := by
  constructor
  · rintro ⟨i,l,r,h⟩
    change i ≤ A.len at r
    exact ⟨A.len-i,by omega,by omega,h⟩
  rintro ⟨i,l,r,h⟩
  exact ⟨A.len-i,by omega,show A.len-i ≤ A.len by omega,by simp only [reverse,sub_sub_cancel,h]⟩

structure Meets : Prop where
  edge : A.finish = B.start
  overlap : ∀ z, A.visits z → B.visits z → z = A.finish

def append (h : A.Meets B) : Route where
  len := A.len+B.len
  atTime i := if i ≤ A.len then A.atTime i else B.atTime (i-A.len)
  nonneg := add_nonneg A.nonneg B.nonneg
  step i l r := by
    rcases lt_trichotomy i A.len with a|a|a
    · rw [ite_eq_left a.le,ite_eq_left (by omega)]
      exact A.step i l a
    · subst i
      rw [ite_eq_left le_rfl,ite_eq_right (by omega),show A.len+1-A.len = 0+1 by omega]
      change Adj A.finish _
      rw [h.edge]
      exact B.step 0 le_rfl (by omega)
    rw [ite_eq_right a.not_ge,ite_eq_right (by omega),show i+1-A.len = i-A.len+1 by omega]
    exact B.step _ (by omega) (by omega)
  simple i l r j a b eq := by
    have sep (x y : ℤ) (u : 0 ≤ x) (v : x ≤ A.len) (w : A.len < y)
        (e : y ≤ A.len+B.len) (t : A.atTime x = B.atTime (y-A.len)) : False := by
      have q := h.overlap _ ⟨x,u,v,t⟩ ⟨y-A.len,by omega,by omega,rfl⟩
      have := B.simple (y-A.len) (by omega) (by omega) 0 le_rfl B.nonneg (q.trans h.edge)
      omega
    split_ifs at eq
    · exact A.simple _ l (by omega) _ a (by omega) eq
    · exact (sep i j l (by omega) (by omega) b eq).elim
    · exact (sep j i a (by omega) (by omega) r eq.symm).elim
    have := B.simple (i-A.len) (by omega) (by omega) (j-A.len) (by omega) (by omega) eq
    omega

variable (h : A.Meets B)

theorem earlier {i : ℤ} (a : i ≤ A.len) : (A.append B h).atTime i = A.atTime i :=
  ite_eq_left a

theorem later {i : ℤ} (a : 0 ≤ i) :
    (A.append B h).atTime (A.len+i) = B.atTime i := by
  rcases eq_or_lt_of_le a with e|e
  · subst i
    rw [add_zero,A.earlier B h le_rfl]
    exact h.edge
  change (if A.len+i ≤ A.len then _ else _) = _
  rw [ite_eq_right (by omega),add_sub_cancel_left]

theorem append_start : (A.append B h).start = A.start := A.earlier B h A.nonneg

theorem append_finish : (A.append B h).finish = B.finish := A.later B h B.nonneg

theorem append_visits (z : Site) :
    (A.append B h).visits z ↔ A.visits z ∨ B.visits z := by
  constructor
  · rintro ⟨i,l,r,e⟩
    change i ≤ A.len+B.len at r
    by_cases a : i ≤ A.len
    · exact Or.inl ⟨_,l,a,(A.earlier B h a).symm.trans e⟩
    right
    exact ⟨i-A.len,by omega,by omega,(ite_eq_right a).symm.trans e⟩
  rintro (⟨i,l,r,e⟩|⟨i,l,r,e⟩)
  · exact ⟨_,l,show i ≤ A.len+B.len by have := B.nonneg; omega,(A.earlier B h r).trans e⟩
  exact ⟨_,add_nonneg A.nonneg l,show A.len+i ≤ A.len+B.len by omega,(A.later B h l).trans e⟩

def fold (w : Word) (len : (w.length : ℤ) = A.len+1) : Fold w where
  pos i := A.atTime i.val
  avoid := by
    intro i j e
    have := A.simple i.val (by omega) (by omega) j.val (by omega) (by omega) e
    exact Fin.ext (by omega)
  step i j e := by
    rw [← e,Int.natCast_add,Int.natCast_one]
    exact A.step _ (by omega) (by omega)

end Route
end TriAPX
