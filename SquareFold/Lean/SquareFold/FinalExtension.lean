module

public import SquareFold.FinalAccept
public import SquareFold.FinalY
public import SquareFold.MixedOpposite

/-! The 30-by-30 comparison is sound in either reading.
The remaining requirement is its finite numerical coverage. -/
@[expose] public section
namespace SquareFold.Units
open SquareHP Middle Large Swing.Arcs
variable {w : Word} {s t : Finset (Idx w)} {v W : ℤ}

theorem final_extension (six : SixPrices s t v) (pairsOK : Swing.PairPrices s t v)
    (prices : SharedPrices s t v) (mixed : MixedPrices s t v) :
    Extension (finalCut W) s t v W := by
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
  have earlier := mixed_extension (W := W) opposite six pairsOK prices mixed
    rev H M B d sides ms mt low eq boundK h free extra bound base hx hy gap old
  refine final_accept _ _ (apart_arms rev s t d) eq num nx singles bound ?_ e f ?_ gap ?_ earlier ?_ ?_ ?_
  · rw [capEq,lenEq,eq]
    exact py
  · rw [capEq,sy,sx]
    exact (even_bill rev s t d (h.1 rev false)).trans boundK
  · rw [sy]
    have := Arc.reverse_gap rev d sides (by omega)
    unfold F
    omega
  · rw [capEq]
    intro small ss tt T
    change E+q+r = 30 at ss
    change F+q+l = 30 at tt
    have s' : s.card = 30 := by unfold E at ss; omega
    have t' : t.card = 30 := by unfold F at tt; omega
    have z := mixed rev W low
    have left := Mixed.center_tables sides d Finset.subset_union_left Finset.subset_union_right
      z small s' t' lost
    have right := Mixed.partner_tables sides d Finset.subset_union_left Finset.subset_union_right
      z small t'
    have solo := Mixed.partner_solo sides d Finset.subset_union_left Finset.subset_union_right
      z small t' (prices rev (by omega : v < 23)) py
    refine ⟨left,right,solo,?_⟩
    intro ny na
    exact (Mixed.alternative sides d Finset.subset_union_left Finset.subset_union_right
      z small (by omega) t' (by omega)).imp_left fun h =>
        List.Pairwise.imp (fun a => le_trans a (add_le_add_right lost _)) h
  · rw [capEq,sy,sx]
    have b := (rounded_bill rev s t d (h.1 rev true)).trans boundK
    rw [← eq] at b
    exact b
  have paid := (saved_min d (extra rev) (h.1 rev true)).trans boundK
  rw [← eq] at paid
  rw [sub_add_eq_add_sub,add_right_comm]
  exact paid

end SquareFold.Units
