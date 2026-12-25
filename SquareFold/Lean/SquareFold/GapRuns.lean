module

public import SquareFold.GapPrice
public import SquareFold.JointBridge

/-! Restrict one arm to a single bin of isolated sites. Recompute
its units and keep all opposite units. The gap owner is unchanged. -/
@[expose] public section
namespace SquareFold.Units
open SquareHP Cuts
variable {w : Word} {A B : Finset (Idx w)} {rev : Bool} {v x y : ℤ}

def partX (rev : Bool) (A B : Finset (Idx w)) (y : ℤ) :=
  (isolated A B).filter fun i => ownerX rev B i = y

def partY (rev : Bool) (A B : Finset (Idx w)) (x : ℤ) :=
  (isolated B A).filter fun i => ownerY rev A i = x

theorem partX_sub : partX rev A B y ⊆ A :=
  (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)

theorem partY_sub : partY rev A B x ⊆ B :=
  (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)

theorem left_gap (d : Disjoint A B) (m : y ∈ armB rev B) (pos : 0 ≤ v)
    (p : runPrice rev (partX rev A B y) B v false) :
    min (outX rev A B y:ℤ) (B.card:ℤ) ≤ v := by
  let S := partX rev A B y
  change min (S.card:ℤ) (B.card:ℤ) ≤ _
  by_cases ne : (armA rev S).Nonempty
  · have ds : Disjoint S B := d.mono_left partX_sub
    apply gap_price ds _ _ p
    · apply split_left ne (apart_arms _ _ _ ds) (reflected.mp m)
      intro a ha
      obtain ⟨i,h,e⟩ := Finset.mem_image.mp (head_mem ha)
      have o := (Finset.mem_filter.mp h).2
      unfold ownerX at o
      rw [← e]
      omega
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r h
    obtain ⟨i,e⟩ := Finset.mem_filter.mp h
    obtain ⟨a,b⟩ := Finset.mem_product.mp i
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp a).1).2 ⟨_,b,e⟩
  rw [← Finset.card_pos,cardA] at ne
  have := (limits S).1
  omega

theorem right_gap (d : Disjoint A B) (m : x ∈ armA rev A)
    (p : runPrice rev A (partY rev A B x) v false) :
    min (A.card:ℤ) (outY rev A B x:ℤ) ≤ v := by
  let T := partY rev A B x
  have ds : Disjoint A T := d.mono_right partY_sub
  apply gap_price ds _ _ p
  · apply split_right ⟨_,m⟩ (apart_arms _ _ _ ds) m
    intro b hb
    have a := reflected.mp (head_mem (reflected.mp hb))
    rw [sub_sub_cancel] at a
    obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp a
    exact (Finset.mem_filter.mp h).2
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro r h
  obtain ⟨i,e⟩ := Finset.mem_filter.mp h
  obtain ⟨a,b⟩ := Finset.mem_product.mp i
  exact (Finset.mem_filter.mp (Finset.mem_filter.mp b).1).2 ⟨_,a,e.symm⟩

def Peaks (rev : Bool) (A B : Finset (Idx w)) (v : ℤ) :=
  (∀ y ∈ armB rev B, min (outX rev A B y:ℤ) (B.card:ℤ) ≤ v) ∧
  (∀ x ∈ armA rev A, min (A.card:ℤ) (outY rev A B x:ℤ) ≤ v)

theorem Peaks.raise {z : ℤ} (p : Peaks rev A B v) (h : v ≤ z) : Peaks rev A B z :=
  ⟨fun _ m => (p.1 _ m).trans h,fun _ m => (p.2 _ m).trans h⟩

theorem peak_witness (w : Word) (c : ℕ) (rev : Bool) :
    ∃ f : Fold w, Peaks rev (arms w c).1 (arms w c).2 (score c f) := by
  let A := (arms w c).1
  let B := (arms w c).2
  have d : Disjoint A B := arms_disjoint w c
  have left : ∃ f : Fold w, ∀ y ∈ armB rev B,
      min (outX rev A B y:ℤ) (B.card:ℤ) ≤ score c f := by
    by_cases ne : (armB rev B).Nonempty
    · obtain ⟨y,m,h⟩ := Finset.exists_max_image _ (outX rev A B) ne
      obtain ⟨f,e⟩ := Sites.subset_witness (w := w) (c := c) rev
        (partX_sub (rev := rev) (B := B) (y := y)) (Finset.Subset.refl B)
      have b := left_gap d m (by unfold score; omega) (e false)
      exact ⟨f,fun z hz => (min_le_min (Int.ofNat_le.mpr (h z hz)) le_rfl).trans b⟩
    exact ⟨line w,fun _ i => (ne ⟨_,i⟩).elim⟩
  have right : ∃ f : Fold w, ∀ x ∈ armA rev A,
      min (A.card:ℤ) (outY rev A B x:ℤ) ≤ score c f := by
    by_cases ne : (armA rev A).Nonempty
    · obtain ⟨x,m,h⟩ := Finset.exists_max_image _ (outY rev A B) ne
      obtain ⟨f,e⟩ := Sites.subset_witness (w := w) (c := c) rev (Finset.Subset.refl A)
        (partY_sub (rev := rev) (A := A) (x := x))
      have b := right_gap d m (e false)
      exact ⟨f,fun z hz => (min_le_min le_rfl (Int.ofNat_le.mpr (h z hz))).trans b⟩
    exact ⟨line w,fun _ i => (ne ⟨_,i⟩).elim⟩
  obtain ⟨f,l⟩ := left
  obtain ⟨g,r⟩ := right
  refine ⟨selectFold c f g,?_⟩
  rw [select_score]
  exact ⟨fun _ m => le_max_of_le_left (l _ m),fun _ m => le_max_of_le_right (r _ m)⟩

end SquareFold.Units
