module

public import SquareHP.Charge

/-! Both endpoint contacts extend straight on many of the counted paths. -/
@[expose] public section
namespace SquareHP.Rails.Size.Program
open scoped Classical
variable {s : Size} (B : s.Program) (f : Fold B.schedule.tape.word)

noncomputable def good := Finset.univ \ (B.bends f false ∪ B.bends f true)

theorem good_iff (i : B.Entry f) : i ∈ B.good f ↔ ∀ e, ¬ (B.pick f i).Bent e := by
  simp [good,bends,Bool.forall_bool]

theorem good_size :
    3*(B.spanning f).card ≤ (B.good f).card + 2*s.largest + 4 := by
  let U := B.bends f false ∪ B.bends f true
  have eq : (B.good f).card + U.card = (B.spanning f).card := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
    rw [Finset.card_univ,Fintype.card_coe] at h
    exact h
  have h : U.card ≤ (B.bends f false).card + (B.bends f true).card :=
    Finset.card_union_le _ _
  have := B.bend_bound f false
  have := B.bend_bound f true
  omega

theorem many_good (low : 672*(s.ceiling-f.score) < s.mobile) :
    955*s.anchor < (B.good f).card := by
  have h := B.spanning_bound f
  have a := B.good_size f
  have := s.lower
  unfold largest at a
  unfold guards extra anchor at *
  omega

theorem some_good (low : 672*(s.ceiling-f.score) < s.mobile) :
    (B.good f).Nonempty := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (B.many_good f low))

end SquareHP.Rails.Size.Program
