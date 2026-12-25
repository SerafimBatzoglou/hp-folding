module
public import TriAPX.SlotOrder

/-! Exact incoming and outgoing slots in the four families of the frame. -/
@[expose] public section
namespace TriAPX.Slots
variable {k r i s t a b c d : ℕ}

structure Group (k s t a b c d : ℕ) : Prop where
  first : arm k s false = a
  second : arm k s true = b
  third : arm k t false = c
  fourth : arm k t true = d

theorem base (h : r < 4*k) :
    Group k (times k r).1 (times k r).2 (slot k r 0)
      (slot k r (if r < 2*k then 3 else 1)) (slot k r 2) (slot k r (if r < 2*k then 1 else 3)) := by
  obtain ⟨_,_,x,y,u,v⟩ := both h
  constructor <;> simp only [arm,x,y,u,v,port] <;> by_cases e : r < 2*k <;> simp [e]

theorem groupC (h : i < k) :
    Group k i (4*k-1-i) (if i = 0 then 0 else 4*k+4*i)
      (4*k+4*i+3) (4*k+4*i+2) (if i = 0 then 1 else 4*k+4*i+1) := by
  by_cases e : i = 0
  · subst i
    simpa [times,slot,show 0 < 2*k by omega] using base (k := k) (r := 0) (by omega)
  have t := base (k := k) (r := k+i) (by omega)
  simp only [times,slot,ite_eq_right e,ite_eq_right (show k+i ≠ 0 by omega),
    ite_eq_right (show ¬ k+i ≤ k by omega),ite_eq_left (show k+i < 2*k by omega)] at t ⊢
  convert t using 1 <;> omega

theorem groupA (h : i < k) :
    Group k (k+i) (8*k-1-i) (8*k+2*i) (8*k+2*i+1) (16*k-2*i-2) (16*k-2*i-1) := by
  have t := base (k := k) (r := 2*k+i) (by omega)
  simp only [times,slot,ite_eq_right (show 2*k+i ≠ 0 by omega),
    ite_eq_right (show ¬ 2*k+i ≤ k by omega),ite_eq_right (show ¬ 2*k+i < 2*k by omega),
    ite_eq_left (show 2*k+i < 3*k by omega)] at t
  simp at t
  convert t using 1 <;> omega

theorem groupD (h : i < k) :
    Group k (2*k+i) (6*k-1-i) (10*k+2*i) (10*k+2*i+1) (14*k-2*i-2) (14*k-2*i-1) := by
  have t := base (k := k) (r := 3*k+i) (by omega)
  simp only [times,slot,ite_eq_right (show 3*k+i ≠ 0 by omega),
    ite_eq_right (show ¬ 3*k+i ≤ k by omega),ite_eq_right (show ¬ 3*k+i < 2*k by omega),
    ite_eq_right (show ¬ 3*k+i < 3*k by omega)] at t
  simp at t
  convert t using 1 <;> omega

theorem groupB (h : i < k) :
    Group k (4*k+i) (7*k-1-i) (4*i+2) (4*i+5) (4*i+4) (4*i+3) := by
  have t := base (k := k) (r := 1+i) (by omega)
  simp only [times,slot,ite_eq_right (show 1+i ≠ 0 by omega),
    ite_eq_left (show 1+i ≤ k by omega),ite_eq_left (show 1+i < 2*k by omega)] at t
  convert t using 1 <;> omega

end TriAPX.Slots
