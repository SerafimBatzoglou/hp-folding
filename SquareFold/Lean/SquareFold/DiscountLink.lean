module

public import SquareFold.DiscountStep

/-! A one-step switch in physical order must use adjacent
columns of the full alignment, before filtering. -/
@[expose] public section
namespace SquareFold.Alignment
open SquareHP SquareFold.Units

def Link (a b : Tab) := Precedes a b ∧ Progress a b

variable {w : Word} {A B : Finset (Idx w)} {d : Disjoint A B} {h : units B < units A}
  {k : ℕ} {rev u : Bool} {p q : Aligned} {x : ℤ}

theorem linked_rows (d : Disjoint A B) (h : units B < units A) (k : ℕ) (rev : Bool) :
    Closed (fun a b => Link (flank rev a) (flank rev b)) (columnsAt d h k) := by
  have r := column_projection d h k rev
  have a := closed_map ((closed_cells _).rotate r)
  have b := closed_map ((closed_progress _).rotate r)
  apply List.isChain_iff_getElem.mpr
  intro i m
  exact ⟨List.isChain_iff_getElem.mp a i m,List.isChain_iff_getElem.mp b i m⟩

theorem unit_columns (i : p ∈ columnsAt d h k) (j : q ∈ columnsAt d h k)
    (a : marker rev u p = .inr x) (b : marker rev u q = .inl (x+1)) :
    Link p.1 q.1 ∧ Link p.2 q.2 := by
  obtain ⟨M,⟨t,rfl⟩,s⟩ := (column_trace d h k u rev).order
  rw [← List.map_rotate,List.pairwise_map] at s
  have e : site (marker rev u q) = site (marker rev u p)+1 := by rw [a,b]; rfl
  obtain ⟨U,V,z⟩ := adjacent_int (f := site ∘ marker rev u) s
    (List.mem_rotate.mpr i) (List.mem_rotate.mpr j) e
  have c (v : Bool) := List.isChain_iff_forall_rel_of_append_cons_cons.mp
    (chain_rotation (linked_rows d h k v) (List.IsRotated.forall _ t).symm) z
  exact ⟨c false,c true⟩

theorem flag_of_unit {a : Ending ℤ}
    (i : Cell.plain x (some a) ∈ (reading d h rev).cells) (f : x = a.tip+1) :
    a.run.flag := by
  obtain ⟨g,b,j,e⟩ := plain_source i
  unfold Reading.ending at e
  split at e
  · cases e
    simp only [reading,hasFlag]
    rw [List.getLast?_eq_some_getLast (by
      have := ‹0 < (sizes _ b).length›
      simp only [sizes,List.length_map,List.length_zip] at this
      exact List.length_pos_iff.mp (by omega))]
    rw [f] at g
    exact decide_eq_true g
  contradiction

end SquareFold.Alignment
