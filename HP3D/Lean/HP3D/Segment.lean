module

public import HP3D.Gaps

/-! Restrict an arbitrary competing fold to a contiguous segment.
In particular deleting P tails preserves the exact score. -/
@[expose] public section
namespace HP3D
open FccHP Letter

variable {u w : Word}

structure Segment (u w : Word) where
  ix : Idx u → Idx w
  start : ℕ
  index : ∀ i, (ix i).val = start + i.val
  letters : ∀ i, w.get (ix i) = u.get i

namespace Segment

def middle (l u r : Word) : Segment u (l ++ (u ++ r)) where
  ix i := ⟨l.length + i.val, by simp; omega⟩
  start := l.length
  index _ := rfl
  letters i := by
    simp only [List.get_eq_getElem, List.getElem_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, List.getElem_append_left i.isLt]

variable (s : Segment u w)

theorem injective : Function.Injective s.ix := by
  intro i j h
  have eq := congrArg Fin.val h
  rw [s.index, s.index] at eq
  exact Fin.ext (Nat.add_left_cancel eq)

def cut (f : Fold w) : Fold u where
  pos i := f.pos (s.ix i)
  lattice i := f.lattice _
  unique := f.unique.comp s.injective
  step i j h := f.step _ _ (by rw [s.index,s.index]; omega)

def region := (hs u).image s.ix

theorem subset : s.region ⊆ hs w := by
  intro i h
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
  rw [mem_hs, s.letters]
  exact mem_hs.mp hj

def owned (f : Fold w) (i : Idx w) :=
  (hs w).filter fun j => i.val+1 < j.val ∧ Adj (f.pos i) (f.pos j)

theorem owned_image (f : Fold w) (i : Idx u) :
    (owned (s.cut f) i).image s.ix =
      s.region.filter fun j => (s.ix i).val + 1 < j.val ∧ Adj (f.pos (s.ix i)) (f.pos j) := by
  ext j
  simp only [owned, region, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨k,⟨a,b,c⟩,rfl⟩
    exact ⟨⟨k,a,rfl⟩,by rw [s.index,s.index]; omega,c⟩
  · rintro ⟨⟨k,a,rfl⟩,b,c⟩
    rw [s.index,s.index] at b
    exact ⟨k,⟨a,by omega,c⟩,rfl⟩

theorem sum_score (f : Fold w) :
    (s.cut f).score = ∑ i ∈ s.region, (s.region.filter fun j =>
      i.val+1 < j.val ∧ Adj (f.pos i) (f.pos j)).card := by
  unfold Fold.score
  rw [region, Finset.sum_image s.injective.injOn]
  apply Finset.sum_congr rfl
  intro i _
  exact (Finset.card_image_of_injective _ s.injective).symm.trans
    (congrArg Finset.card (s.owned_image f i))

theorem score_le (f : Fold w) : (s.cut f).score ≤ ∑ i ∈ s.region, (owned f i).card := by
  rw [s.sum_score]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.card_le_card
  intro j hj
  exact Finset.mem_filter.mpr ⟨s.subset (Finset.mem_filter.mp hj).1,
    (Finset.mem_filter.mp hj).2⟩

theorem score_eq (f : Fold w) (h : s.region = hs w) : (s.cut f).score = f.score := by
  rw [s.sum_score, h]
  rfl

theorem score_add {v : Word} (s' : Segment v w) (f : Fold w)
    (d : Disjoint s.region s'.region) : (s.cut f).score + (s'.cut f).score ≤ f.score := by
  apply le_trans (Nat.add_le_add (s.score_le f) (s'.score_le f))
  rw [← Finset.sum_union d]
  exact Finset.sum_le_sum_of_subset (Finset.union_subset s.subset s'.subset)

end Segment

def tails (l : ℕ) (u : Word) (r : ℕ) : Word :=
  List.replicate l P ++ (u ++ List.replicate r P)

def strip (l : ℕ) (u : Word) (r : ℕ) : Segment u (tails l u r) :=
  Segment.middle _ _ _

theorem region_strip (l : ℕ) (u : Word) (r : ℕ) :
    (strip l u r).region = hs (tails l u r) := by
  apply Finset.Subset.antisymm (strip l u r).subset
  intro i hi
  rw [mem_hs] at hi
  have bounds : l ≤ i.val ∧ i.val < l + u.length := by
    rw [List.get_eq_getElem] at hi
    unfold tails at hi
    have h : (List.replicate l P).length = l := List.length_replicate
    by_cases a : i.val < l
    · rw [List.getElem_append_left (by omega),List.getElem_replicate] at hi
      contradiction
    rw [List.getElem_append_right (by omega)] at hi
    by_cases b : i.val - (List.replicate l P).length < u.length
    · omega
    rw [List.getElem_append_right (by omega),List.getElem_replicate] at hi
    contradiction
  let j : Idx u := ⟨i.val-l,by omega⟩
  have eq : (strip l u r).ix j = i := by
    apply Fin.ext
    rw [Segment.index]
    simp only [strip, Segment.middle, List.length_replicate, j]
    omega
  refine Finset.mem_image.mpr ⟨j,?_,eq⟩
  rw [mem_hs, ← (strip l u r).letters, eq]
  exact hi

theorem strip_score (l : ℕ) (u : Word) (r : ℕ) (f : Fold (tails l u r)) :
    ((strip l u r).cut f).score = f.score :=
  (strip l u r).score_eq f (region_strip l u r)

end HP3D
