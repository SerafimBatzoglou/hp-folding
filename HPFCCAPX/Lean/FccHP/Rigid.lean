module

public import FccHP.Program

/-! The row comparison is reversible. Applying the two-row theorem
in both directions fixes both phases at once. -/
@[expose] public section
namespace FccHP.Tag
variable {q : ℕ} {P : Tag q → Prop} {x y a b : Tag q}

theorem Correspond.rev (h : Correspond P x a) : Correspond P a.flip x.flip := by
  rcases h with rfl|⟨p,t⟩
  · left
    simp only [back]
  · exact .inr ⟨t,by rw [flip_flip]; exact p⟩

theorem Guard.rigid (g : Guard P) (low : x.Follows y) (high : a.Follows b)
    (left : Correspond P x a) (right : Correspond P y b) :
    y = x.next ∧ b = a.next ∧ a = x.next.next ∧ b = y.next.next := by
  have e := g.no_flip low high left right
  have e' := g.no_flip high.rev low.rev right.rev left.rev
  have t : b = a.next := by
    have u := congrArg (fun z : Tag q => z.flip.next) e'
    simpa only [flip_flip,back] using u.symm
  subst y b
  have phase := g.phase left right
  exact ⟨rfl,rfl,phase,congrArg next phase⟩

theorem Guard.comparison_iff (g : Guard P) (low : x.Follows y) :
    (a.Follows b ∧ Correspond P x a ∧ Correspond P y b) ↔
      (y = x.next ∧ a = x.next.next ∧ b = y.next.next) := by
  constructor
  · rintro ⟨high,left,right⟩
    obtain ⟨h,_,u,v⟩ := g.rigid low high left right
    exact ⟨h,u,v⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨follows_iff.mpr (.inl rfl),.inl rfl,.inl rfl⟩

end FccHP.Tag
