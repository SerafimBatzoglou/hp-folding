module

public import SquareFold.MarkedRun

/-! Compare the same marked bill with the number of double incidences
and the physical capacity of the separated centers. -/
@[expose] public section
namespace SquareFold.Middle

def demand (m M J q I G : ℤ) : Prop :=
  M < m-2*q+I → 8*q-J-2*I ≤ 6*M+6 →
    2*G+8*I ≤ 24*q-2*J-4*(m-M)+4

end SquareFold.Middle

namespace SquareFold.Units
open SquareHP Middle Large
variable {w : Word} {s t : Finset (Idx w)} {v m W M : ℤ}

theorem center_occupied (s t : Finset (Idx w)) :
    (edges (centers s) t).card + (isolated t s).card ≤ t.card := by
  have k : (edges (centers s) t).card ≤ (t \ isolated t s).card := by
    apply Finset.card_le_card_of_injOn Prod.snd
    · intro p hp
      obtain ⟨a,e⟩ := Finset.mem_filter.mp hp
      obtain ⟨b,c⟩ := Finset.mem_product.mp a
      exact Finset.mem_sdiff.mpr ⟨c,fun r =>
        (Finset.mem_filter.mp r).2 ⟨_,center_sub s b,e.symm⟩⟩
    intro p hp q hq e
    obtain ⟨a,x⟩ := Finset.mem_filter.mp hp
    obtain ⟨b,y⟩ := Finset.mem_filter.mp hq
    have i := (Finset.mem_product.mp a).1
    have j := (Finset.mem_product.mp b).1
    have := center_gap i j
    have := center_gap j i
    rw [e] at x
    unfold Along at x y
    exact Prod.ext (Fin.ext (by omega)) e
  have u : isolated t s ⊆ t := Finset.filter_subset _ _
  have := Finset.card_le_card u
  rw [Finset.card_sdiff_of_subset u] at k
  omega

theorem occupied_bound (c : RealIncidence s t v) (low : v < W)
    (lt : (units t:ℤ) < units s) :
    Middle.v t.card (2*W-1) (units t) (units s) ≤ 4*(2*most s t-twiceCount s t) := by
  have mono : Middle.v t.card (2*W-1) (units t) (units s) ≤ directedCost s t v := by
    unfold directedCost Middle.v
    linarith only [mul_le_mul_of_nonneg_right (show 2*v+1 ≤ 2*W-1 by omega)
      (show 0 ≤ (units s:ℤ) by omega)]
  have := c (Int.ofNat_lt.mp lt)
  have := center_occupied s t
  have := total_most s t
  unfold twiceCount
  omega

theorem Comparison.demand (h : Comparison s t v) (d : Disjoint s t)
    (mp : 0 < m) (ms : m ≤ s.card) (mt : m ≤ t.card)
    (pos : 0 ≤ M) (low : v < W) (pk : Peaks (preferred s t) s t M) :
    Middle.demand m M (j m s.card t.card (2*W-1) (units t) (units s))
      (most s t) (twiceCount s t) (highCost s t) := by
  let p := h.products d (by omega) (by omega)
  let J := j m s.card t.card (2*W-1) (units t) (units s)
  let r := m-2*most s t+twiceCount s t
  have u := total_most s t
  have k : K s t v ≤ 4*most s t+2*m-J := by
    have e := mul_le_mul_of_nonneg_right (show 2*v+1 ≤ 2*W-1 by omega)
      (show 0 ≤ (units s:ℤ)+units t by omega)
    unfold K J j
    linarith only [e,u]
  intro lt cap
  have x : r ≤ ((isolated s t).card:ℤ) := by unfold r twiceCount; omega
  have y : r ≤ ((isolated t s).card:ℤ) := by unfold r twiceCount; omega
  have vs : M < s.card := (lt.trans_le x).trans_le
    (Int.ofNat_le.mpr (Finset.card_filter_le _ _))
  have vt : M < t.card := (lt.trans_le y).trans_le
    (Int.ofNat_le.mpr (Finset.card_filter_le _ _))
  have l : Parts p.xs M := bins_parts fun i mem => by have := pk.1 i mem; omega
  have b : Parts p.ys M := bins_parts fun i mem => by have := pk.2 i mem; omega
  have z := l.marked b pos lt (x.trans (Int.ofNat_le.mpr p.totalX))
    (y.trans (Int.ofNat_le.mpr p.totalY)) p.insert (by unfold J at k; omega)
  have := p.marked false
  have := p.marked true
  unfold J at k
  unfold highCost
  omega

end SquareFold.Units
