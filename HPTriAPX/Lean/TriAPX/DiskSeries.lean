module
public import TriAPX.LabeledUnit

/-! Construct the level lists directly from the occurrences of the
periodically labeled local words inside the host spelling. -/
@[expose] public section
namespace TriAPX.DiskLabels
open Slots
variable {α : Type} {D : DiskLabels} {B : Triples α}

structure Series (D : DiskLabels) (B : Triples α) where
  count : Fin D.levels → ℕ
  disk : ∀ h, Fin (count h) → Outer 1 D.spacing
  rack : ∀ h i, (disk h i).rack = D.rack h i.val
  entry : ∀ h i, (disk h i).slideText.Insert B
  order : ∀ h i j, i.val < j.val →
    (entry h i).start + (disk h i).slideText.s < (entry h j).start
  cover : ∀ a, D.base < B.tag a → ∃ h i u, a = (entry h i).key u

namespace Series
variable (S : D.Series B)

theorem code (h : Fin D.levels) (i : Fin (S.count h)) (a : PairId 1) :
    B.tag ((S.entry h i).key a) = D.label h i.val a.1 := by
  rw [(S.entry h i).tag]
  change (S.disk h i).rack.markSize a.1 = _
  rw [S.rack,D.tag]

include S in
theorem tags (a : α) : B.tag a ≤ D.bound := by
  by_cases m : D.base < B.tag a
  · obtain ⟨h,i,u,rfl⟩ := S.cover a m
    rw [S.code]
    exact (D.limits _ _ _).2
  unfold bound
  omega

variable [Fintype α] (h : Fin D.levels)

def item (i : Fin (S.count h)) := (S.disk h i).item (S.entry h i)

theorem size (i : Fin (S.count h)) (a : PairId 1) :
    (block B.word ((S.entry h i).mark a)).card = 2*D.label h i.val a.1+1 := by
  rw [Triples.Insert.mark,B.mark_size,S.code]

theorem ordered (i j : Fin (S.count h)) (lt : i.val < j.val) :
    (S.item h i).hi.val < (S.item h j).lo.val := by
  change B.spelling.pad + (S.entry h i).start + (S.disk h i).slideText.s <
    B.spelling.pad + (S.entry h j).start
  have := S.order h i j lt
  omega

theorem reserved (i : Fin (S.count h)) (t : Fin 4) (a : Idx B.word)
    (m : a ∈ markers B.word) (e : (block B.word ((S.item h i).pair t).u).card =
      (block B.word a).card) :
    (a = ((S.item h i).pair t).u ∨ a = ((S.item h i).pair t).v) ∨
      ∃ j, i ≠ j ∧ a ∈ (S.item h j).rootsOf := by
  let u := owner (Eight.visit (S.entry h i).rev t false)
  have g := e
  change (block B.word ((S.entry h i).mark u)).card = _ at g
  obtain ⟨b,rfl⟩ := B.markers_iff.mp m
  rw [S.size,B.mark_size] at g
  have c := D.limits h i.val u.1
  obtain ⟨l,j,v,rfl⟩ := S.cover b (by omega)
  rw [S.code] at g
  have eq := D.collision (show D.label h i.val u.1 = D.label l j.val v.1 by omega)
  obtain rfl := eq.1
  by_cases k : i = j
  · subst j
    left
    apply (S.disk _ i).own_pair (S.entry _ i) _ t v e
    rw [S.rack]
    exact D.distinct _ _
  right
  exact ⟨j,k,((S.disk _ j).root_iff (S.entry _ j)).mpr ⟨v,rfl⟩⟩

theorem period (i j : Fin (S.count h)) (lt : i.val < j.val)
    (a : Idx B.word) (m : a ∈ (S.item h i).rootsOf)
    (b : Idx B.word) (n : b ∈ (S.item h j).rootsOf)
    (e : (block B.word a).card = (block B.word b).card) : ∃ k, j.val = i.val+k*D.period := by
  obtain ⟨u,rfl⟩ := ((S.disk h i).root_iff (S.entry h i)).mp m
  obtain ⟨v,rfl⟩ := ((S.disk h j).root_iff (S.entry h j)).mp n
  rw [S.size,S.size] at e
  have g : D.label h i.val u.1 = D.label h j.val v.1 := by omega
  exact D.multiple lt (D.collision g).2.1

def level : Level B.word D.period where
  n := S.count h
  item := S.item h
  ordered := S.ordered h
  reserved := S.reserved h
  period := S.period h

end Series
end TriAPX.DiskLabels
