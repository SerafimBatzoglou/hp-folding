module

public import FccHP.Assemble

/-! H counts are additive. Even very long spacers cost no H. -/
@[expose] public section
namespace FccHP
open Letter
variable {w u v : Word} {i j : Idx w} {o n m k r s M q : ℕ}
  {L : Alphabet q k M} {a t : Tag q}
variable {xs ys zs : List (Tag q)}

theorem hs_append (u v : Word) : (hs (u++v)).card = (hs u).card + (hs v).card := by
  have e (i : Idx (u++v)) : i.val < u.length+v.length := by
    rw [← List.length_append]; exact i.isLt
  have l := (Prints.all (u++v)).before
  have r := (Prints.all (u++v)).after
  have left : ((hs (u++v)).filter (fun i => i.val < u.length)).card = (hs u).card := by
    apply Finset.card_bij (fun i a => (⟨i.val,(Finset.mem_filter.mp a).2⟩ : Idx u))
    · intro i a
      rw [mem_hs,← l.read i _ (by simp)]
      exact mem_hs.mp (Finset.mem_filter.mp a).1
    · intro i _ j _ eq
      exact Fin.ext (congrArg (fun z : Idx u => z.val) eq)
    · intro j hj
      let i : Idx (u++v) := ⟨j.val,by rw [List.length_append]; omega⟩
      have black : i ∈ hs (u++v) := by
        rw [mem_hs,l.read i j (by simp [i])]
        exact mem_hs.mp hj
      exact ⟨i,Finset.mem_filter.mpr ⟨black,j.isLt⟩,rfl⟩
  have right : ((hs (u++v)).filter (fun i => ¬i.val < u.length)).card = (hs v).card := by
    apply Finset.card_bij (fun i a =>
      (⟨i.val-u.length,by have := e i; have := (Finset.mem_filter.mp a).2; omega⟩ : Idx v))
    · intro i a
      have := (Finset.mem_filter.mp a).2
      rw [mem_hs,← r.read i _ (by dsimp; omega)]
      exact mem_hs.mp (Finset.mem_filter.mp a).1
    · intro i a j b eq
      have := (Finset.mem_filter.mp a).2
      have := (Finset.mem_filter.mp b).2
      have same : i.val-u.length = j.val-u.length := congrArg Fin.val eq
      exact Fin.ext (by omega)
    · intro j hj
      let i : Idx (u++v) := ⟨u.length+j.val,by rw [List.length_append]; omega⟩
      have black : i ∈ hs (u++v) := by
        rw [mem_hs,r.read i j (by simp [i])]
        exact mem_hs.mp hj
      exact ⟨i,Finset.mem_filter.mpr ⟨black,by dsimp [i]; omega⟩,Fin.ext (by dsimp [i]; omega)⟩
  rw [← left,← right,Finset.card_filter_add_card_filter_not]

theorem hs_spacer (n : ℕ) : hs (spacer n) = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro i
  have p := (Prints.all (spacer n)).spacer_P (i := i) (by omega)
    (by have := spacer_length n; omega)
  rw [mem_hs,p]
  simp

end FccHP
