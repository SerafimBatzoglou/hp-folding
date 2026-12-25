module

public import SquareFold.MixedAccept
public import SquareFold.MixedLimits
public import SquareFold.MixedPlans

/-! The only geometric hypothesis here concerns at most two bins
of the partner arm. Center limits are now unconditional. -/
@[expose] public section
namespace SquareFold.Units
open SquareHP Middle Large Swing.Arcs
variable {w : Word} {s t : Finset (Idx w)} {v W : ℤ}

def Opposite : Prop :=
  ∀ {w : Word} {s t : Finset (Idx w)} {rev : Bool} {W F : ℤ},
    Alignment.Sides s t → Disjoint s t →
    Mixed.Low (Sites.board rev (s ∪ t)) W → W ≤ 23 →
    F ≤ ((lengthsY rev s t).sum:ℤ) →
    yEx (units s) (units t) (t.card-(units t:ℤ)) F (lengthsY rev s t).length = false

theorem mixed_extension (opp : Opposite) (six : SixPrices s t v) (pairsOK : Swing.PairPrices s t v)
    (prices : SharedPrices s t v) (mixed : MixedPrices s t v) :
    Extension (mixCut W) s t v W := by
  intro rev H M B q p l r x y k E F d sides ms mt low eq boundK h free extra bound base hx hy gap old
  have num : (t.card:ℤ)-units t = (pairs (Y rev t)).card := by
    have := pair_count (Y rev t)
    rw [Y_count,Y_card] at this
    omega
  have nx : (s.card:ℤ)-units s = (pairs (X rev s)).card := by
    have := pair_count (X rev s)
    rw [X_count,X_card] at this
    omega
  have singles : 2*(units t:ℤ)-t.card = 2*(count (Y rev t):ℤ)-(Y rev t).card := by
    rw [Y_count,Y_card]
  have e : E ≤ ((lengthsX rev s t).sum:ℤ) := by rw [totalX rev s t mt]; exact hx
  have f : F ≤ ((lengthsY rev s t).sum:ℤ) := by rw [totalY rev s t ms]; exact hy
  have capEq : E+q+r-((s.card:ℤ)-units s) = units s := by unfold E; omega
  have lenEq : F+q+l = t.card := by unfold F; omega
  have sy : (t.card:ℤ)-units t+(2*(units t:ℤ)-t.card) = units t := by omega
  have sx : (units s:ℤ)-(s.card-units s) = 2*(units s:ℤ)-s.card := by omega
  have loss := Swing.lost_bound rev s t
  dsimp only at loss
  rw [← eq] at loss
  have lost : Swing.lost s t ≤ min ((s.card:ℤ)-units s-p.g) ((s.card:ℤ)-units s-(q-l+1)/2) := loss
  have py := (six rev).cap low base
  have near (small : W ≤ 23) := prices rev (by omega : v < 23)
  refine mixed_accept _ _ (apart_arms rev s t d) eq num nx singles bound ?_ e f ?_ gap ?_ old ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [capEq,lenEq,eq]
    exact py
  · rw [capEq,sy,sx]
    exact (even_bill rev s t d (h.1 rev false)).trans boundK
  · rw [sy]
    have := Arc.reverse_gap rev d sides (by omega)
    unfold F
    omega
  · rw [capEq]
    intro small
    exact (x_limit sides d Finset.subset_union_left Finset.subset_union_right
      (near small) bound).trans lost
  · rw [capEq,lenEq,eq]
    intro small
    exact y_limit sides d Finset.subset_union_left Finset.subset_union_right (near small) py
  · rw [capEq,sy]
    intro small
    exact Mixed.first_two sides d Finset.subset_union_left Finset.subset_union_right
      (mixed rev W low) small lost
  · rw [capEq,sy]
    intro small
    exact opp sides d (mixed rev W low) small f
  · intro room
    exact (pairsOK rev W low room).imp (fun z => le_trans z (add_le_add_left lost _))
  · rw [capEq,sy,sx]
    have b := (rounded_bill rev s t d (h.1 rev true)).trans boundK
    rw [← eq] at b
    exact b
  have paid := (saved_min d (extra rev) (h.1 rev true)).trans boundK
  rw [← eq] at paid
  rw [sub_add_eq_add_sub,add_right_comm]
  exact paid

end SquareFold.Units
