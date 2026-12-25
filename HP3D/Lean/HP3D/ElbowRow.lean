module

public import HP3D.Elbow

/-! Realize every two-gap repair using only the two slots belonging
to the original gaps, regardless of the traversal orientation. -/
@[expose] public section
namespace HP3D.Lower
open Grid FccHP Finset

theorem horizontal (x y z : ℤ) (h : y = 0 ∨ y = 1) :
    Elbow (pt x y z) (pt (x+1) y z) (pt (x+2) y z)
      (tip (x+1-y) y z) (tip (x+1-y+1) y z) (out y) := by
  have clear (c : ℤ) :
      pt c y z ∉ lanes (tip (x+1-y) y z) (tip (x+1-y+1) y z) (out y) := by
    rintro (⟨i,t⟩|⟨i,t⟩)
    · exact slot_free (x+1-y) y z c y z h (t ▸ in_slot _ _ _ h i)
    exact slot_free (x+1-y+1) y z c y z h (t ▸ in_slot _ _ _ h i)
  refine ⟨slot_pair _ _ _ h,?_,?_,?_,?_,?_,?_,?_,clear _,clear _,clear _⟩
  · rcases h with rfl|rfl <;> simp [tip,step_delta] <;> decide
  · apply Step.symm
    rcases h with rfl|rfl <;> simp [tip,step_delta,show x+1+1=x+2 by omega] <;> decide
  · simp [step_delta]; decide
  · simp [step_delta]; decide
  · apply Step.symm
    rcases h with rfl|rfl <;> simp [tip,step_delta] <;> decide
  · rcases h with rfl|rfl <;> simp [tip,step_delta] <;> decide
  intro t
  have := congrFun t 0
  simp at this

namespace Row
variable (w : Row) (i : ℕ)

def entrance := tip (w.port i) w.y w.z

theorem elbow : Elbow (w.pointAt i) (w.pointAt (i+1)) (w.pointAt (i+2))
    (w.entrance i) (w.entrance (i+1)) (out w.y) := by
  cases h : w.rev
  · have a := horizontal (w.x + i) _ w.z w.face
    simp only [pointAt,along,entrance,port,line,h,Bool.false_eq_true,ite_false,
      Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    rw [← add_assoc,← add_assoc,
      show w.x+(i:ℤ)+1+1-w.y = w.x+i+1-w.y+1 by omega]
    exact a
  have a := (horizontal (w.x - i - 2) _ w.z w.face).flip
  simp only [pointAt,along,entrance,port,line,h,ite_true,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  rw [show w.x-(i:ℤ)-2+2 = w.x-i by omega,show w.x-(i:ℤ)-2+1 = w.x-(i+1) by omega,
    show w.x-(i:ℤ)-2 = w.x-(i+2) by omega,
    show w.x-((i:ℤ)+1)-w.y+1 = w.x-i-1+1-w.y by omega,
    show w.x-((i:ℤ)+1)-w.y = w.x-(i+1)-1+1-w.y by omega] at a
  exact a

theorem repair (s : Space) (hold : w.owns i ⊆ s i) (next : w.owns (i+1 : ℕ) ⊆ s (i+1))
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    Placed [m,n] (territory w.pointAt s i (i+2)) (w.pointAt i) (w.pointAt (i+2)) 10
      ({site (w.pointAt i),site (w.pointAt (i+2))} ∪
        Elbow.saved (w.entrance i) (w.entrance (i+1)) m n) := by
  refine ((w.elbow i).repair m n hm hn).mono ?_ le_rfl (Subset.refl _)
  rintro p (rfl|rfl|rfl|⟨j,rfl⟩|⟨j,rfl⟩)
  · exact .inl ⟨i,le_rfl,by omega,rfl⟩
  · exact .inl ⟨i+1,by omega,by omega,rfl⟩
  · exact .inl ⟨i+2,by omega,le_rfl,rfl⟩
  · exact .inr ⟨i,le_rfl,by omega,hold (in_slot _ _ _ w.face j)⟩
  exact .inr ⟨i+1,by omega,by omega,next (in_slot _ _ _ w.face j)⟩

end Row
end HP3D.Lower
