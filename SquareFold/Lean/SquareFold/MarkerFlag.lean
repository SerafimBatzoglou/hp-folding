module

public import SquareFold.MarkerSeam

/-! A prior flag refers exactly to the plain center in this
cell, including an insertion across the circular seam. -/
@[expose] public section
namespace SquareFold.Alignment
open SquareHP SquareFold.Units

theorem prior_end {R : Reading ℤ ℤ} {x : ℤ} {q : Ending ℤ}
    (i : Cell.plain x (some q) ∈ R.cells) :
    ∃ T, List.IsRotated R.order (.inr q.tip :: .inl x :: T) := by
  obtain ⟨⟨p,a⟩,s,t⟩ := List.mem_flatMap.mp i
  obtain ⟨U,r,z⟩ := prevs_next s
  have b := (pieces_ok R.positive).1 a (r.mem_iff.mpr List.mem_cons_self)
  rcases List.mem_cons.mp t with e|e
  · obtain ⟨rfl,u⟩ := Cell.plain.inj e
    have v : (ys a.run).getLast? = some q.tip := by
      unfold Reading.ending at u
      split at u
      · cases u
        exact List.getLast?_eq_some_getLast _
      contradiction
    obtain ⟨V,g⟩ := balanced_last b v
    have y := (circular R.positive).trans (rotate_flat r tokens)
    have w : tokens a = (.inl a.plain :: V) ++ [.inr q.tip] := by rw [tokens,g]; rfl
    rw [List.flatMap_cons,w,List.append_assoc] at y
    have c := y.trans List.isRotated_append
    cases U with
    | nil =>
      have h := Option.some.inj z
      subst p
      exact ⟨V,c⟩
    | cons j U =>
      have h : j=p := Option.some.inj z
      subst j
      exact ⟨_,c⟩
  obtain ⟨z,k,g⟩ := List.mem_map.mp e
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp k
  contradiction

theorem prior_neighbor {w : Word} {A B : Finset (Idx w)} {d : Disjoint A B}
    {h : units B < units A} {rev : Bool} {x : ℤ} {q : Ending ℤ}
    (i : Cell.plain x (some q) ∈ (reading d h rev).cells) (f : q.run.flag) : x = q.tip+1 := by
  obtain ⟨T,r⟩ := prior_end i
  have s := r.map site
  change List.IsRotated ((inventory A B rev).map site) (q.tip::x::T.map site) at s
  rw [inventory,last_order] at s
  have u := (prior_flag i f).2
  obtain ⟨z,S,e,l,b⟩ := sorted_next (Finset.sortedLT_sort _).pairwise s
    ((Finset.mem_sort _).mpr (Finset.mem_union_left _ u)) (by omega)
  have := (List.cons.inj e).1
  omega

end SquareFold.Alignment
