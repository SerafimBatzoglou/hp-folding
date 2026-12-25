module

public import FccHP.Subwalk

/-! Concatenate two disjoint nonempty walks across an actual FCC edge. -/
@[expose] public section
namespace FccHP.Fold
variable {u v w : Word} {a b c d : Site} {f : Fold u} {g : Fold v} {h : Fold w}

def joint (f : Fold u) (g : Fold v) (i : Idx (u++v)) : Site :=
  if l : i.val < u.length then f.pos ⟨i.val,l⟩
  else g.pos ⟨i.val-u.length,by have := i.isLt; simp only [List.length_append] at this; omega⟩

theorem joint_left {i : Idx (u++v)} (l : i.val < u.length) :
    joint f g i = f.pos ⟨i.val,l⟩ := dite_eq_left l

theorem joint_right {i : Idx (u++v)} (l : u.length ≤ i.val) :
    joint f g i = g.pos ⟨i.val-u.length,by have := List.length_append (as := u) (bs := v); omega⟩ :=
  dite_eq_right (by omega)

theorem joint_inj (dis : Disjoint f.occupied g.occupied) : Function.Injective (joint f g) := by
  have diff (i : Idx u) (j : Idx v) : f.pos i ≠ g.pos j := by
    intro e
    exact Finset.disjoint_left.mp dis (mem_occupied.mpr ⟨_,e⟩) (mem_occupied.mpr ⟨j,rfl⟩)
  intro i j eq
  by_cases l : i.val < u.length
  · rw [joint_left l] at eq
    by_cases r : j.val < u.length
    · rw [joint_left r] at eq
      exact Fin.ext (congrArg (Fin.val (n := u.length)) (f.unique eq))
    rw [joint_right (by omega)] at eq
    exact (diff _ _ eq).elim
  rw [joint_right (by omega)] at eq
  by_cases r : j.val < u.length
  · rw [joint_left r] at eq
    exact (diff _ _ eq.symm).elim
  rw [joint_right (by omega)] at eq
  have h := congrArg Fin.val (g.unique eq)
  exact Fin.ext (by dsimp at h; omega)

def joinWalk (p : f.Pins a b) (q : g.Pins c d) (edge : Adj b c)
    (dis : Disjoint f.occupied g.occupied) : Fold (u++v) where
  pos := joint f g
  lattice i := by unfold joint; split; exact f.lattice _; exact g.lattice _
  unique := joint_inj dis
  step i j e := by
    by_cases left : j.val < u.length
    · rw [joint_left (show i.val < u.length by omega), joint_left left]
      exact f.step _ _ e
    by_cases right : u.length ≤ i.val
    · rw [joint_right right, joint_right (by omega)]
      exact g.step _ _ (by dsimp; omega)
    rw [joint_left (show i.val < u.length by omega),joint_right (by omega),
      p.2.2 _ (by dsimp; omega), q.2.1 _ (by dsimp; omega)]
    exact edge

end FccHP.Fold
