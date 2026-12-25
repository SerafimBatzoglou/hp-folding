module

public import CubicHP.Links

/-! Sharp bound on exceptional H positions, including the two free ends. -/
@[expose] public section
namespace CubicHP.Spell
open Letter

variable {w : Word} {k : ℕ}

theorem Marked.prepend (h : Marked w k) (u : Word) (E : Finset ℕ)
    (first : ¬ Hot (u++w) 0 ∧ Hot (u++w) 1 ∧ Hot (u++w) 2)
    (head : ∀ i < u.length, Hot (u++w) i → i ≠ 1 → i ∉ E → Linked (u++w) i)
    (joint : u.length + 1 ∉ E → Linked (u++w) (u.length+1)) :
    Marked (u++w) (k+E.card) := by
  obtain ⟨F,le,ok⟩ := h.cover
  refine ⟨first.1,first.2.1,first.2.2,F.image (u.length+·) ∪ E,?_,?_⟩
  · exact (Finset.card_union_le ..).trans (Nat.add_le_add_right
      (Finset.card_image_le.trans le) _)
  intro i hit ne out
  have n : i ∉ E := fun e => out (Finset.mem_union_right _ e)
  by_cases lt : i < u.length
  · exact head _ lt hit ne n
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt lt)
  by_cases a : j = 1
  · subst j
    exact joint n
  apply Linked.shift
  apply ok _ ((hot_append ..).mp hit) a
  exact fun m => out (Finset.mem_union_left _ (Finset.mem_image_of_mem _ m))

theorem Marked.dimer (h : Marked w k) : Marked (P::H::H::P::P::w) k := by
  apply h.prepend [P,H,H,P,P] ∅ (by simp)
  · intro i lt hi ne _
    change i < 5 at lt
    have e : i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    have z : i = 2 := by rcases e with e|e|e|e <;> subst i <;> simp_all
    subst i
    exact ⟨⟨1,by simp [Link]⟩,⟨6,by simp [Link,h.zero,h.one]⟩⟩
  · intro _
    exact ⟨⟨2,by simp [Link,h.zero,h.one]⟩,⟨7,by simp [Link,h.one,h.two]⟩⟩

theorem Marked.triple (h : Marked w k) : Marked (P::H::H::H::P::P::w) k := by
  apply h.prepend [P,H,H,H,P,P] ∅ (by simp)
  · intro i lt hi ne _
    change i < 6 at lt
    have e : i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    have z : i = 2 ∨ i = 3 := by rcases e with e|e|e|e|e <;> subst i <;> simp_all
    rcases z with rfl|rfl
    · exact ⟨⟨1,by simp [Link]⟩,⟨3,by simp [Link]⟩⟩
    · exact ⟨⟨2,by simp [Link]⟩,⟨7,by simp [Link,h.zero,h.one]⟩⟩
  · intro _
    exact ⟨⟨3,by simp [Link,h.zero,h.one]⟩,⟨8,by simp [Link,h.one,h.two]⟩⟩

theorem Marked.connector (h : Marked w k) (n : ℕ) :
    Marked (P::H::H::H::P::P::(List.replicate n P ++ w)) (k+2) := by
  let u := P::H::H::H::P::P::List.replicate n P
  have len : u.length = n+6 := by simp [u]
  have card : ({3,u.length+1} : Finset ℕ).card = 2 :=
    Finset.card_pair (by omega)
  rw [← card]
  apply h.prepend u {3,u.length+1} (by simp [u])
  · intro i lt hi ne out
    have inHead : u[i]? = some H := by
      rw [Hot,List.getElem?_append_left lt] at hi
      exact hi
    rw [Finset.mem_insert] at out
    have small : i < 6 := by
      by_contra g
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt g)
      rw [Nat.add_comm] at inHead
      simp [u,List.getElem?_replicate] at inHead
    have e : i = 0 ∨ i = 2 ∨ i = 4 ∨ i = 5 := by
      have no : i ≠ 3 := fun z => out (.inl z)
      omega
    have z : i = 2 := by rcases e with e|e|e|e <;> subst i <;> simp_all [u]
    subst i
    exact ⟨⟨1,by simp [u,Link]⟩,⟨3,by simp [u,Link]⟩⟩
  · simp

theorem marked_last : Marked [P,H,H,H,P] 1 := by
  refine ⟨by simp,by simp,by simp,{3},by simp,?_⟩
  intro i hi ne out
  have lt := index_of_hot hi
  change i < 5 at lt
  simp only [Finset.mem_singleton] at out
  have e : i = 0 ∨ i = 2 ∨ i = 4 := by omega
  have z : i = 2 := by rcases e with e|e|e <;> subst i <;> simp_all
  subst i
  exact ⟨⟨1,by simp [Link]⟩,⟨3,by simp [Link]⟩⟩

theorem Marked.dimers (h : Marked w k) (n : ℕ) : Marked (Spell.dimers n w) k := by
  induction n with
  | zero => exact h
  | succ _ ih => exact ih.dimer

theorem Marked.through (h : Marked w k) (qs : List ℕ) : Marked (Spell.through qs w) k := by
  induction qs with
  | nil => exact h
  | cons q _ ih => exact (ih.dimers q).triple

theorem marked_emit (g m : ℕ) (s : Strand) (ss : List Strand) :
    Marked (emit g m s ss) (2*ss.length+1) := by
  induction ss generalizing s with
  | nil => exact marked_last.through _
  | cons t ts ih =>
    rw [List.length_cons,show 2*(ts.length+1)+1 = 2*ts.length+1+2 by omega]
    exact ((ih t).connector _).through _

theorem exceptions_bound (g m : ℕ) (ss : List Strand) :
    (exceptional (word g m ss)).card ≤ 2*ss.length := by
  cases ss with
  | nil =>
    have eq : exceptional [P] = ∅ := by
      ext i
      have e : i = ⟨0,by decide⟩ := by
        apply Fin.ext
        have lt : i.val < 1 := i.isLt
        change i.val = 0
        omega
      subst i
      simp [mem_exceptional]
    rw [word,eq]
    simp
  | cons s ss =>
    rw [word,List.length_cons]
    exact (marked_emit g m s ss).bound.trans (by omega)

end CubicHP.Spell
