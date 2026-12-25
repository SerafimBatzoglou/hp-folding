module

public import SquareFold.DrawingTile
public import SquareFold.Moves

/-! Reuse the horizontal layers already proved for the interval
algorithm. Preserve the entire upper region, including the rays
promised to a following vertical turn. -/
@[expose] public section
namespace SquareFold.Drawing
open SquareHP Rung

variable {f g : ℕ} {d e h x : ℤ} {F I G J : Prop}

theorem flat_left (a : flat f) : left f = (0,0) := by
  unfold flat at a
  exact ite_eq_right (by omega)

theorem flat_right (a : flat f) : right f = (1,0) := by
  unfold flat at a
  exact ite_eq_right (by omega)

def horizontal (a : flat f) (b : flat g) (l : Layer d e h x F I G J)
    (fi : F → west f) (ii : I → east f) (go : west g → G) (jo : east g → J) :
    Tile f g d e where
  a := ⟨l.left.path,l.left.span.le,l.left.unique,l.left.step⟩
  b := ⟨l.rightPath,l.right.span.le,
    fun _ _ il iu jl ju eq => l.right.unique _ _ il iu jl ju (reflect_inj eq),l.right_step⟩
  x := x
  y := h
  startA := (l.left.start.trans (flat_left a).symm)
  startB := (l.right_start.trans (flat_right a).symm)
  endA := by simp [flat_left b,l.left.finish,offset]
  endB := by simp [flat_right b,l.right_finish,offset]
  apart := l.apart
  inA i il iu := by
    apply (flat_free a _).mpr
    change 0 < (l.left.path i).2 ∨ _
    rcases (l.left.band i il.le iu).1.eq_or_lt with q|q
    · obtain ⟨u,v⟩ := l.left.bottom i il iu q.symm
      exact Or.inr ⟨q.symm,Or.inl ⟨fi u,v⟩⟩
    exact Or.inl q
  inB i il iu := by
    apply (flat_free a _).mpr
    rcases (l.right.band i il.le iu).1.eq_or_lt with q|q
    · obtain ⟨u,v⟩ := l.right_bottom i il iu q.symm
      exact Or.inr ⟨q.symm,Or.inr ⟨ii u,v⟩⟩
    exact Or.inl q
  outA i p il iu freeP := by
    change l.left.path i ≠ _
    intro eq
    have le := (l.left.band i il iu).2
    have hi := (flat_free b p).mp freeP
    have a : (l.left.path i).2 = h+p.2 := congrArg Prod.snd eq
    have c : (l.left.path i).1 = x+p.1 := congrArg Prod.fst eq
    rcases iu.eq_or_lt with rfl|lt
    · rw [l.left.finish] at c; dsimp at c; omega
    obtain ⟨no,lo⟩ := l.left.top i il lt (by omega)
    apply no ∘ go
    rcases hi with u|⟨_,⟨w,_⟩|⟨_,z⟩⟩
    · omega
    · exact w
    omega
  outB i p il iu freeP := by
    change l.rightPath i ≠ _
    intro eq
    have le : (l.rightPath i).2 ≤ h := (l.right.band i il iu).2
    have hi := (flat_free b p).mp freeP
    have a : (l.rightPath i).2 = h+p.2 := congrArg Prod.snd eq
    have c : (l.rightPath i).1 = x+p.1 := congrArg Prod.fst eq
    rcases iu.eq_or_lt with rfl|lt
    · rw [l.right_finish] at c; dsimp at c; omega
    obtain ⟨no,lo⟩ := l.right_top i il lt (by omega)
    apply no ∘ jo
    rcases hi with u|⟨_,⟨_,z⟩|⟨w,_⟩⟩
    · omega
    · omega
    exact w
  room p fp := (flat_free a _).mpr (Or.inl (show 0 < h+p.2 by
    have := above _ fp
    have := l.left.up
    omega))

end SquareFold.Drawing
