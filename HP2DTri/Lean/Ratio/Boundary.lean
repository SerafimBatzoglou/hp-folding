module
public import Ratio.Turn

/-! A mixed chain edge and its turn each use a boundary slot.
Overlaps use distinct pairs of consecutive changing steps. -/
@[expose] public section
namespace Ratio
open Finset

def centers (A : Finset ℕ) := A.filter (fun i => i+1 ∈ A)

variable {A : Finset ℕ} {X : Finset Site} {d : ℕ → Dart}

theorem turn_count (hd : ∀ i ∈ A, d i ∈ boundary X)
    (hi : Set.InjOn d A)
    (near : ∀ i ∈ A, ∀ j ∈ A, turn X (d i) = d j → i ≤ j+1 ∧ j ≤ i+1) :
    2 * A.card ≤ (boundary X).card + (centers A).card := by
  classical
  let E := A.image d
  let T := A.image (turn X ∘ d)
  have nE : E.card = A.card := card_image_of_injOn hi
  have nT : T.card = A.card := by
    apply card_image_of_injOn
    intro i h j g e
    have he := congrArg (back X) e
    simp only [Function.comp_apply, back_turn (hd _ h), back_turn (hd _ g)] at he
    exact hi h g he
  have union : E ∪ T ⊆ boundary X := by
    intro x hx
    rcases mem_union.mp hx with e|t
    · obtain ⟨i,h,rfl⟩ := mem_image.mp e
      exact hd _ h
    · obtain ⟨i,h,rfl⟩ := mem_image.mp t
      exact turn_mem (hd _ h)
  have witness : ∀ x ∈ E ∩ T, ∃ i j, i ∈ A ∧ j ∈ A ∧ turn X (d i) = x ∧ d j = x := by
    intro x hx
    obtain ⟨e,t⟩ := mem_inter.mp hx
    obtain ⟨i,h,u⟩ := mem_image.mp t
    obtain ⟨j,g,v⟩ := mem_image.mp e
    exact ⟨i,j,h,g,u,v⟩
  choose! src dst spec using witness
  have sides (x : Dart) (hx : x ∈ E ∩ T) : src x + 1 = dst x ∨ dst x + 1 = src x := by
    obtain ⟨h,g,u,v⟩ := spec x hx
    have hne : src x ≠ dst x := fun eq => turn_ne (hd _ h)
      (u.trans (by rw [eq,v]))
    obtain ⟨_,_⟩ := near _ h _ g (u.trans v.symm)
    omega
  have inter : (E ∩ T).card ≤ (centers A).card := by
    apply card_le_card_of_injOn (fun x => min (src x) (dst x))
    · intro x hx
      obtain ⟨h,g,-⟩ := spec x hx
      apply mem_filter.mpr
      change min (src x) (dst x) ∈ A ∧ min (src x) (dst x) + 1 ∈ A
      rcases sides x hx with a|a
      · rw [min_eq_left (by omega),a]
        exact ⟨h,g⟩
      · rw [min_eq_right (by omega),a]
        exact ⟨g,h⟩
    · intro x hx y hy e
      change min (src x) (dst x) = min (src y) (dst y) at e
      obtain ⟨h,_,u,v⟩ := spec x hx
      obtain ⟨_,_,s,t⟩ := spec y hy
      have ax := sides x hx
      have ay := sides y hy
      by_cases he : dst x = dst y
      · exact v.symm.trans (by rw [he,t])
      have a : dst x = src y := by omega
      have b : dst y = src x := by omega
      exfalso
      apply no_two_cycle (hd _ h)
      have ex : x = d (src y) := v.symm.trans (congrArg d a)
      have ey : y = d (src x) := t.symm.trans (congrArg d b)
      exact (congrArg (turn X) (u.trans ex)).trans (s.trans ey)
  have bound := card_le_card union
  have size := card_union_add_card_inter E T
  omega

end Ratio
