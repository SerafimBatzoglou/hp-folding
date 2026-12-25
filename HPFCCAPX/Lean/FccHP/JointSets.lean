module

public import FccHP.JointWalk
public import FccHP.HLetters

/-! Concatenation preserves both subwalks and has precisely the
union of their occupied sites and H sites. -/
@[expose] public section
namespace FccHP.Fold
variable {u v w : Word} {a b c d : Site} {f : Fold u} {g : Fold v} {h : Fold w}


theorem combine (p : f.Pins a b) (q : g.Pins c d) (edge : Adj b c)
    (dis : Disjoint f.occupied g.occupied) :
    ∃ h : Fold (u++v), h.Pins a d ∧ f.Subwalk h ∧ g.Subwalk h ∧
      h.occupied = f.occupied ∪ g.occupied ∧ h.black = f.black ∪ g.black := by
  let H := joinWalk p q edge dis
  have len : (u++v).length = u.length+v.length := List.length_append
  have lp := p.1
  have rp := q.1
  have pin : H.Pins a d := by
    refine ⟨by omega,?_,?_⟩
    · intro i e
      exact (joint_left (g := g) (f := f) (i := i) (by omega)).trans (p.2.1 _ e)
    · intro i e
      exact (joint_right (f := f) (g := g) (i := i) (by omega)).trans (q.2.2 _ (by dsimp; omega))
  have left : f.Subwalk H := by
    let τ : Idx u → Idx (u++v) := fun i => ⟨i.val,by omega⟩
    apply subwalk_of_map τ
    · exact fun i => joint_left (f := f) (g := g) (i := τ i) i.isLt
    · exact fun i => (Prints.all (u++v)).before.read (τ i) i (by simp [τ])
    · intro i j e; exact e
  have right : g.Subwalk H := by
    let τ : Idx v → Idx (u++v) := fun i => ⟨u.length+i.val,by omega⟩
    apply subwalk_of_map τ
    · intro i
      refine (joint_right (f := f) (g := g) (i := τ i) (by dsimp [τ]; omega)).trans ?_
      exact congrArg g.pos (Fin.ext (by dsimp [τ]; omega))
    · exact fun i => (Prints.all (u++v)).after.read (τ i) i (by simp [τ])
    · intro i j e; simp only [Along,τ] at *; omega
  refine ⟨H,pin,left,right,?_,?_⟩
  · symm
    apply Finset.eq_of_subset_of_card_le (Finset.union_subset left.sites right.sites)
    rw [Finset.card_union_of_disjoint dis]
    simp only [occupied,Finset.card_image_of_injective _ (Fold.unique _),
      Finset.card_univ,Fintype.card_fin,len,le_refl]
  · symm
    apply Finset.eq_of_subset_of_card_le (Finset.union_subset left.black right.black)
    rw [Finset.card_union_of_disjoint (dis.mono f.black_subset_occupied g.black_subset_occupied)]
    simp only [black,Finset.card_image_of_injective _ (Fold.unique _),hs_append,le_refl]

end FccHP.Fold
