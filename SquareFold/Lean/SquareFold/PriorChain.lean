module

public import SquareFold.MarkerPlan

/-! Local predecessor invariants on a circular list. Duplicate a
row to include the closing transition, including a one-element loop. -/
@[expose] public section
namespace SquareFold.Alignment

variable {α β : Type} {L M : List α} {R : α → α → Prop}

def Closed (R : α → α → Prop) (L : List α) := (L++L).IsChain R

theorem Closed.rotate (h : Closed R L) (r : List.IsRotated L M) : Closed R M := by
  obtain ⟨A,B,rfl,rfl⟩ := rotation_cut r
  have t : ((A++B)++(A++B)++(A++B)).IsChain R := by
    cases a : A++B with
    | nil => simp
    | cons x S =>
      unfold Closed at h
      rw [a] at h
      refine h.append h.left_of_append ?_
      intro y i z j
      obtain ⟨T,e⟩ := List.getLast?_eq_some_iff.mp (Option.mem_def.mp i)
      have q : x = z := Option.some.inj (Option.mem_def.mp j)
      subst z
      simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at i
      obtain ⟨U,f⟩ := List.getLast?_eq_some_iff.mp (Option.mem_def.mp i)
      exact List.isChain_iff_forall_rel_of_append_cons_cons.mp h
        (l₁ := U) (l₂ := S) (by conv => lhs; lhs; rw [f]
                                rw [List.append_assoc]; rfl)
  exact t.infix ⟨A,B,by simp [List.append_assoc]⟩

theorem Closed.previous {x : α} (h : Closed R L) (m : x ∈ L) :
    ∃ y ∈ L, R y x := by
  obtain ⟨P,Q,e⟩ := List.mem_iff_append.mp m
  have ne : L++P ≠ [] := by simp [e]
  obtain ⟨T,g⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast ne)
  have r : L++L = T ++ (L++P).getLast ne :: x :: Q := by
    calc
      L++L = L++(P++x::Q) := congrArg (L++·) e
      _ = _ := by rw [← List.append_assoc]; conv => lhs; lhs; rw [g]
                  rw [List.append_assoc]; rfl
  have i := List.getLast_mem ne
  exact ⟨_,(List.mem_append.mp i).elim id (fun k => (show P ⊆ L by rw [e]; exact List.subset_append_left _ _) k),
    List.isChain_iff_forall_rel_of_append_cons_cons.mp h r⟩

theorem closed_map {f : α → β} {S : β → β → Prop} (h : Closed S (L.map f)) :
    Closed (fun x y => S (f x) (f y)) L := by
  rw [Closed,← List.isChain_map,List.map_append]
  exact h

theorem closed_prev_pairs (L : List α) :
    Closed (fun x y => x.1 = y.2) (L.zip (prevs L)) := by
  let Z := L.zip (prevs L)
  have t : ∀ i (h : i+1 < (Z++Z).length),
      ((Z++Z).map Prod.fst)[i]? = ((Z++Z).map Prod.snd)[i+1]? := by
    intro i h
    simp only [List.map_append,Z,List.map_fst_zip (prevs_length _).ge,
      List.map_snd_zip (prevs_length _).le]
    have v := prevs_one L
    simp only [Z,List.length_append,List.length_zip] at h
    generalize prevs L = M at v h ⊢
    rw [← v] at h ⊢
    cases M with
    | nil => simp at h
    | cons x S =>
      simp only [List.rotate_cons_succ,List.rotate_zero,List.length_append,List.length_cons] at h ⊢
      rw [List.cons_append,List.getElem?_cons_succ,← List.append_assoc,
        List.getElem?_append_left (by simp; simp at h; omega),List.append_assoc,List.singleton_append]
  apply List.isChain_iff_getElem.mpr
  intro i h
  change i+1 < (Z++Z).length at h
  have q := t i h
  simp only [List.getElem?_map,List.getElem?_eq_getElem h,
    List.getElem?_eq_getElem (show i < (Z++Z).length by omega),Option.map_some,Option.some.injEq] at q
  exact q

end SquareFold.Alignment
