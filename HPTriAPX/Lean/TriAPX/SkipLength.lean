module
public import TriAPX.SkipTime

/-! A shortcut saves precisely the number of letters in its open
interval. Count only shortcuts entirely between two observations. -/
@[expose] public section
namespace TriAPX.Skips
open Finset
variable {w : Word} {f : Fold w} {l r i j : Idx w} (K : Skips f l r)

def betweenEdges (i j : Idx w) := K.edges.filter fun a => i ≤ a.1 ∧ a.2 ≤ j

def saving (i j : Idx w) : ℕ :=
  ∑ a ∈ K.betweenEdges i j, (a.2.val-a.1.val-1)

def removedSites (i j : Idx w) := (K.betweenEdges i j).biUnion fun a => Ioo a.1 a.2

theorem removed_count (i j : Idx w) : (K.removedSites i j).card = K.saving i j := by
  unfold removedSites
  rw [card_biUnion]
  · simp only [saving,Fin.card_Ioo]
  intro a ha b hb ne
  have n := K.separate a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 ne
  apply disjoint_left.mpr
  intro x h k
  obtain ⟨p,q⟩ := mem_Ioo.mp h
  obtain ⟨u,v⟩ := mem_Ioo.mp k
  exact n.elim (u.not_ge ∘ q.le.trans) (p.not_ge ∘ v.le.trans)

theorem removed_sub (i j : Idx w) : K.removedSites i j ⊆ Ico i j := by
  intro x h
  obtain ⟨a,m,t⟩ := mem_biUnion.mp h
  obtain ⟨_,u,v⟩ := mem_filter.mp m
  obtain ⟨p,q⟩ := mem_Ioo.mp t
  exact mem_Ico.mpr ⟨u.trans p.le,q.trans_le v⟩

theorem divide (hi : i ∈ K.keep) (hj : j ∈ K.keep) :
    K.prior j \ K.prior i = Ico i j \ K.removedSites i j := by
  ext x
  simp only [mem_sdiff,prior,mem_filter,mem_Ico]
  constructor
  · rintro ⟨⟨m,lt⟩,no⟩
    refine ⟨⟨le_of_not_gt (fun k => no ⟨m,k⟩),lt⟩,?_⟩
    intro gone
    obtain ⟨a,n,p⟩ := mem_biUnion.mp gone
    obtain ⟨u,v⟩ := mem_Ioo.mp p
    exact (K.outside m (mem_filter.mp n).1).elim u.not_ge v.not_ge
  rintro ⟨⟨l',r'⟩,rem⟩
  refine ⟨⟨?_,r'⟩,fun k => l'.not_gt k.2⟩
  by_contra outside
  obtain ⟨a,n,p,q⟩ := K.missing
    ⟨(K.bounds hi).1.trans l',r'.le.trans (K.bounds hj).2⟩ outside
  have u := (K.outside hi n).resolve_right (l'.trans_lt q).not_ge
  have v := (K.outside hj n).resolve_left (p.trans r').not_ge
  exact rem (mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨n,u,v⟩,mem_Ioo.mpr ⟨p,q⟩⟩)

theorem length (hi : i ∈ K.keep) (hj : j ∈ K.keep) (le : i ≤ j) :
    K.elapsed i j + K.saving i j = (j.val : ℤ)-i.val := by
  have sub : K.prior i ⊆ K.prior j := by
    intro x hx
    obtain ⟨m,h⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨m,h.trans_le le⟩
  have p := card_sdiff_add_card_eq_card sub
  have q := card_sdiff_add_card_eq_card (K.removed_sub i j)
  rw [K.divide hi hj] at p
  rw [K.removed_count,Fin.card_Ico] at q
  rw [elapsed,abs_of_nonneg (sub_nonneg.mpr (K.monotone le)),rank,rank]
  rw [Fin.le_def] at le
  omega

theorem duration (hi : i ∈ K.keep) (hj : j ∈ K.keep) :
    K.elapsed i j + K.saving (min i j) (max i j) = |(j.val : ℤ)-i.val| := by
  rcases le_total i j with l|r
  · rw [min_eq_left l,max_eq_right l,abs_of_nonneg (sub_nonneg.mpr (Int.ofNat_le.mpr l))]
    exact K.length hi hj l
  rw [min_eq_right r,max_eq_left r,abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr (Int.ofNat_le.mpr r)),elapsed,abs_sub_comm]
  exact K.length hj hi r

end TriAPX.Skips
