module

public import SquareFold.EqualCut
public import SquareFold.ThinGap

/-! One bin against the best available opposite units. When the
opposite list is shorter we can already earn its entire population. -/
@[expose] public section
namespace SquareFold.Units
open SquareHP Cuts

def bonus (e x y : ℕ) := e + min y (max ((e+1)/2) (e-x))

theorem bonus_mono {a b : ℕ} (x y : ℕ) (h : a ≤ b) : bonus a x y ≤ bonus b x y := by
  unfold bonus
  omega

variable {w : Word} {A B : Finset (Idx w)} {rev : Bool} {c : ℕ} {x y : ℤ}

def bestRun (A B : Finset (Idx w)) (e : ℕ) :=
  min B.card (bonus e (A.card-units A) (B.card-units B))

theorem bestRun_mono (A B : Finset (Idx w)) {a b : ℕ} (h : a ≤ b) :
    bestRun A B a ≤ bestRun A B b := min_le_min le_rfl (bonus_mono _ _ h)

theorem bestRun_bound {S : Finset (Idx w)} (sub : S ⊆ A) {v : ℤ}
    (h : let n := min (units S) (units B)
         (n:ℤ) + min n (S.card-units S) + min n (B.card-units B) ≤ v) :
    (bestRun A B S.card:ℤ) ≤ v := by
  have := doubles_mono sub
  have := limits S
  have := limits B
  unfold bestRun bonus
  dsimp only at h
  rcases le_total (units S) (units B) with e|e
  · rw [min_eq_left e] at h
    exact (Int.ofNat_le.mpr (min_le_right _ _)).trans (by omega)
  rw [min_eq_right e] at h
  exact (Int.ofNat_le.mpr (min_le_left _ _)).trans (by omega)

theorem prefer_left (l : A ⊆ (arms w c).1) (r : B ⊆ (arms w c).2)
    (d : Disjoint A B) (m : y ∈ armB rev B) :
    ∃ f : Fold w, (bestRun A B (outX rev A B y):ℤ) ≤ score c f := by
  let S := partX rev A B y
  have sub : S ⊆ A := partX_sub
  change ∃ f : Fold w, (bestRun A B S.card:ℤ) ≤ score c f
  let n := min (units S) (units B)
  obtain ⟨U,u,i,eu,ku⟩ := chooseA rev n (min_le_left _ _)
  obtain ⟨T,t,j,et,kt⟩ := chooseB rev n (min_le_right _ _)
  obtain ⟨f,e⟩ := Sites.subset_witness (w := w) (c := c) rev ((u.trans sub).trans l) (t.trans r)
  refine ⟨f,bestRun_bound sub ?_⟩
  change (n:ℤ) + _ + _ ≤ score c f
  by_cases ne : (armA rev U).Nonempty
  · have ds : Disjoint U B := d.mono_left (u.trans sub)
    have sep : Split (armA rev U) (armB rev T) := by
      apply split_left_sub ne j (apart_arms _ _ _ ds) (reflected.mp m)
      intro a ha
      obtain ⟨p,h,z⟩ := Finset.mem_image.mp (head_mem ha)
      have o := (Finset.mem_filter.mp (u h)).2
      unfold ownerX at o
      rw [← z]
      omega
    have free : edges U T = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p h
      obtain ⟨a,b⟩ := Finset.mem_filter.mp h
      obtain ⟨c,g⟩ := Finset.mem_product.mp a
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp (u c)).1).2 ⟨_,t g,b⟩
    have := full_price (ds.mono_right t) sep free (e false) (eu.trans et.symm)
    omega
  rw [← Finset.card_pos,cardA] at ne
  unfold score
  omega

theorem prefer_right (l : A ⊆ (arms w c).1) (r : B ⊆ (arms w c).2)
    (d : Disjoint A B) (m : x ∈ armA rev A) :
    ∃ f : Fold w, (bestRun B A (outY rev A B x):ℤ) ≤ score c f := by
  let S := partY rev A B x
  have sub : S ⊆ B := partY_sub
  change ∃ f : Fold w, (bestRun B A S.card:ℤ) ≤ score c f
  let n := min (units S) (units A)
  obtain ⟨U,u,i,eu,ku⟩ := chooseA rev n (min_le_right _ _)
  obtain ⟨T,t,j,et,kt⟩ := chooseB rev n (min_le_left _ _)
  obtain ⟨f,e⟩ := Sites.subset_witness (w := w) (c := c) rev (u.trans l) ((t.trans sub).trans r)
  refine ⟨f,bestRun_bound sub ?_⟩
  change (n:ℤ) + _ + _ ≤ score c f
  by_cases ne : (armA rev U).Nonempty
  · have ds : Disjoint A T := d.mono_right (t.trans sub)
    have sep : Split (armA rev U) (armB rev T) := by
      apply split_right_sub ne i (apart_arms _ _ _ ds) m
      intro b hb
      have a := reflected.mp (head_mem (reflected.mp hb))
      rw [sub_sub_cancel] at a
      obtain ⟨p,h,rfl⟩ := Finset.mem_image.mp a
      exact (Finset.mem_filter.mp (t h)).2
    have free : edges U T = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p h
      obtain ⟨a,b⟩ := Finset.mem_filter.mp h
      obtain ⟨c,g⟩ := Finset.mem_product.mp a
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp (t g)).1).2 ⟨_,u c,b.symm⟩
    have := full_price (ds.mono_left u) sep free (e false) (eu.trans et.symm)
    omega
  rw [← Finset.card_pos,cardA] at ne
  unfold score
  omega

end SquareFold.Units
