module

public import SquareFold.TracePlan

/-! Consecutive pieces in the circular list, including the case
in which the sole piece is its own predecessor. -/
@[expose] public section
namespace SquareFold.Alignment

variable {α : Type}

theorem prevs_one (L : List α) : (prevs L).rotate 1 = L := by
  cases L with
  | nil => rfl
  | cons x R =>
    rw [prevs,List.rotate_rotate,Nat.sub_add_cancel (by simp),List.rotate_length]

theorem prevs_next {L : List α} {p q : α} (a : (p,q) ∈ L.zip (prevs L)) :
    ∃ R, List.IsRotated L (q::R) ∧ (R++[q]).head? = some p := by
  obtain ⟨i,j,g⟩ := List.mem_iff_getElem.mp a
  have u : i < L.length := by simp only [List.length_zip] at j; omega
  have v : i < (prevs L).length := by rw [prevs_length]; exact u
  rw [List.getElem_zip,Prod.mk.injEq] at g
  have t : ((prevs L).rotate i).head? = some q := by
    rw [List.head?_rotate v,List.getElem?_eq_getElem v,g.2]
  obtain ⟨R,e⟩ := List.head?_eq_some_iff.mp t
  have s : List.IsRotated L (prevs L) := ⟨_,rfl⟩
  refine ⟨R,s.trans ⟨i,e⟩,?_⟩
  have r : R++[q] = L.rotate i := by
    conv => lhs; rw [← List.rotate_zero (R++[q]),← List.rotate_cons_succ,← e]
    rw [List.rotate_rotate,Nat.add_comm,← List.rotate_rotate,prevs_one]
  rw [r,List.head?_rotate u,List.getElem?_eq_getElem u,g.1]

theorem rotate_flat {β : Type} {L M : List α} (p : List.IsRotated L M) (f : α → List β) :
    List.IsRotated (L.flatMap f) (M.flatMap f) := by
  obtain ⟨A,B,rfl,rfl⟩ := rotation_cut p
  rw [List.flatMap_append,List.flatMap_append]
  exact List.isRotated_append

theorem balanced_last {L : List Token} {y : ℤ} (b : Balanced L)
    (e : (ys L).getLast? = some y) : ∃ U, L = U++[.inr y] := by
  have n : L ≠ [] := by rintro rfl; contradiction
  obtain ⟨U,g⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast n)
  generalize L.getLast n = t at g
  cases t with
  | inl x =>
    have d := b.2
    rw [g,net_append,net_x,net_nil] at d
    have := b.1 _ _ g
    omega
  | inr z =>
    have r : ys L = ys U++[z] := by rw [g,ys,List.filterMap_append]; rfl
    rw [r,List.getLast?_concat] at e
    exact ⟨U,by rwa [← Option.some.inj e]⟩

end SquareFold.Alignment
