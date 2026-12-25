module

public import SquareFold.PairedFilter

/-! Both flags force a unit step to the inserted center.
This is the condition for pricing the insertion at two. -/
@[expose] public section
namespace SquareFold.Alignment
open SquareHP SquareFold.Units

theorem double_mark {sa sb : ℤ → Bool} {a b : Tab} {x y : ℤ} (u : Bool)
    (l : a.slot.partner = some x) (r : b.slot.partner = some y) :
    ∃ m, emit sa sb u a b = some m ∧
      m.tip = if supplies u a.slot.rank b.slot.rank then y else x := by
  cases a <;> cases b <;> simp only [Cell.slot,reduceCtorEq,Option.some.injEq] at l r
  rw [emit]
  split <;> simp_all [Cell.slot]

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
      apply prior_neighbor j
      dsimp only at v
      split at v <;> first | assumption | omega
    contradiction
  rename_i e
  rw [ite_eq_right e] at f
  split at g
  · cases g
    rw [f]
    apply prior_neighbor i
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
    all_goals cases e; contradiction

theorem paired_plan (d : Disjoint A B) (h : units B < units A) (u : Bool) (k : ℕ) :
    onCircle Paired (plan d h u k) := by
  have r (v : Bool) := closed_map ((closed_cells _).rotate (column_projection d h k v))
  apply closed_paired (f := emitAt d h u) (L := columnsAt d h k)
  have c : Closed (fun x y => Precedes x.1 y.1 ∧ Precedes x.2 y.2) (columnsAt d h k) := by
    apply List.isChain_iff_getElem.mpr
    intro j e
    exact ⟨List.isChain_iff_getElem.mp (r false) j e,List.isChain_iff_getElem.mp (r true) j e⟩
  unfold Closed at c ⊢
  apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
  intro x y U V t
  have f := List.isChain_iff_forall_rel_of_append_cons_cons.mp c t
  have j : y ∈ columnsAt d h k ++ columnsAt d h k := by rw [t]; simp
  obtain ⟨l,p⟩ := List.of_mem_zip ((List.mem_append.mp j).elim id id)
  exact backs_step l (List.mem_rotate.mp p) f.1 f.2

end SquareFold.Alignment
