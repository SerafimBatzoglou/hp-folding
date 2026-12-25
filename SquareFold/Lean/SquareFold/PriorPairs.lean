module

public import SquareFold.PriorSwitch

/-! End insertions and adjacent marked columns in the regrouped
rows. The link and predecessor conditions transfer under rotation. -/
@[expose] public section
namespace SquareFold.Prior
open SquareHP Alignment SquareFold.Units

variable {w : Word} {A B : Finset (Idx w)} {d : Disjoint A B} {h : units B < units A}
  {k : ℕ} {u : Bool} {a b : Tab}

def emitAt (d : Disjoint A B) (h : units B < units A) (u : Bool) (p : Aligned) :=
  emit (reading d h false).single (reading d h true).single u p.1 p.2

theorem paired_end {x y : ℤ} {p q : Option (Ending ℤ)}
    (i : Cell.plain x p ∈ (reading d h false).cells)
    (j : Cell.plain y q ∈ (reading d h true).cells)
    (l : Precedes a (.plain x p)) (r : Precedes b (.plain y q)) :
    backs (emitAt d h u (a,b)) (insertEnd u x y p q) := by
  intro z g _ v
  cases p <;> cases q <;> simp only [insertEnd,reduceCtorEq] at g
  obtain ⟨a1,a2⟩ := l _ _ rfl
  obtain ⟨b1,b2⟩ := r _ _ rfl
  obtain ⟨m,c,f⟩ := double_mark (sa := (reading d h false).single)
    (sb := (reading d h true).single) u a1 b1
  rw [a2,b2] at f
  refine ⟨m,c,?_⟩
  split at g
  · rename_i e
    rw [ite_eq_left e] at f
    split at g
    · cases g
      rw [f]
      apply prior_neighbor (d := chosen_disjoint d true) (h := chosen_more h true) (rev := true) j
      dsimp only at v
      split at v <;> first | assumption | omega
    contradiction
  rename_i e
  rw [ite_eq_right e] at f
  split at g
  · cases g
    rw [f]
    apply prior_neighbor (d := chosen_disjoint d false) (h := chosen_more h false) (rev := false) i
    dsimp only at v
    split at v <;> first | assumption | omega
  contradiction

theorem backs_step {x y : Tab}
    (i : x ∈ (reading d h false).cells) (j : y ∈ (reading d h true).cells)
    (l : Precedes a x) (r : Precedes b y) :
    backs (emitAt d h u (a,b)) (emitAt d h u (x,y)) := by
  cases x <;> cases y
  · exact paired_end i j l r
  all_goals
    intro z e f
    simp only [emitAt,emit] at e
    try split at e
    all_goals cases e; exact Bool.noConfusion f

theorem paired_plan (d : Disjoint A B) (h : units B < units A) (u : Bool) (k : ℕ) :
    onCircle Paired (plan d h u k) := by
  have r (v : Bool) := closed_map ((closed_cells _).rotate (column_projection d h k v))
  apply closed_paired (f := emitAt d h u) (L := columnsAt d h k)
  have c : Alignment.Closed (fun x y => Precedes x.1 y.1 ∧ Precedes x.2 y.2) (columnsAt d h k) := by
    apply List.isChain_iff_getElem.mpr
    intro j e
    exact ⟨List.isChain_iff_getElem.mp (r false) j e,List.isChain_iff_getElem.mp (r true) j e⟩
  unfold Alignment.Closed at c ⊢
  apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
  intro x y U V t
  have f := List.isChain_iff_forall_rel_of_append_cons_cons.mp c t
  have j : y ∈ columnsAt d h k ++ columnsAt d h k := by rw [t]; simp
  obtain ⟨l,p⟩ := List.of_mem_zip ((List.mem_append.mp j).elim id id)
  exact backs_step l (List.mem_rotate.mp p) f.1 f.2

variable {w : Word} {A B : Finset (Idx w)} {d : Disjoint A B} {h : units B < units A}
  {k : ℕ} {rev u : Bool} {p q : Aligned} {x : ℤ}

theorem linked_rows (d : Disjoint A B) (h : units B < units A) (k : ℕ) (rev : Bool) :
    Alignment.Closed (fun a b => Link (flank rev a) (flank rev b)) (columnsAt d h k) := by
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

end SquareFold.Prior
