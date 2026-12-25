module

public import SquareFold.WideArcExtension
public import SquareFold.TriangleAccept
public import SquareFold.ArcThree
public import SquareFold.TrianglePhysical

/-! At score 32 the same four-group witness supplies both the
midpoint caps and the comparisons using the three actual gaps. -/
@[expose] public section
namespace SquareFold.Units
open SquareHP Middle Large Swing.Arcs
variable {w : Word} {s t : Finset (Idx w)} {v W : ℤ}

theorem triangle_extension (six : SixPrices s t v) (pairsOK : Swing.PairPrices s t v)
    (prices : WideArcPrices s t v) :
    Extension (triangleCut W) s t v W := by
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
  have mc := Swing.mid_count rev t
  have py := (six rev).cap low base
  have sharp {c : ℤ} (orig : Parts (lengthsY rev s t) c) :
      Parts (lengthsY rev s t)
        (if W ≤ 32 ∧ (t.card:ℤ)-units t = 22 ∧ (units t:ℤ) = 22 ∧ 39 ≤ (units s:ℤ)
         then min c 12 else c) := by
    split
    · rename_i hit
      have k := triangle_single sides d Finset.subset_union_left Finset.subset_union_right
        (prices rev (by omega)) (by omega) (by omega) (by omega)
      exact ⟨orig.pos,fun a i => le_min (orig.cap a i) (k.cap a i)⟩
    exact orig
  have col := sharp py
  refine triangle_accept _ _ (apart_arms rev s t d) eq num nx singles bound ?_ e f ?_ gap ?_ old ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [capEq,lenEq,sy,eq]
    exact col
  · rw [capEq,sy,sx]
    exact (even_bill rev s t d (h.1 rev false)).trans boundK
  · rw [sy]
    have := Arc.reverse_gap rev d sides (by omega)
    unfold F
    omega
  · intro small many big
    rw [capEq] at big
    apply bins_parts
    intro i j
    have pr := triangle_peak sides d Finset.subset_union_left Finset.subset_union_right
      (prices rev (by omega)) j (by omega)
    exact (pr.2.2.2.2 (by omega) (by omega)).trans (add_le_add_right lost _)
  · intro small shape
    rw [capEq] at shape
    apply bins_parts
    intro i j
    have pr := triangle_peak sides d Finset.subset_union_left Finset.subset_union_right
      (prices rev (by omega)) j (by omega)
    rcases shape with hi|hi
    · exact (pr.2.2.1 (by omega) (by omega)).trans (add_le_add_right lost _)
    exact (pr.2.2.2.1 (by omega) (by omega)).trans (add_le_add_right lost _)
  · intro small many big
    rw [capEq] at big
    apply bins_parts
    intro i j
    have pr := triangle_peak sides d Finset.subset_union_left Finset.subset_union_right
      (prices rev (by omega)) j (by omega)
    exact (pr.2.1 (by omega) (by omega)).trans (add_le_add_right lost _)
  · intro small many big
    rw [capEq] at big
    apply bins_parts
    intro i j
    have pr := triangle_peak sides d Finset.subset_union_left Finset.subset_union_right
      (prices rev (by omega)) j (by omega)
    exact (pr.1 (by omega) (by omega)).trans (add_le_add_right lost _)
  · intro small shape
    rw [capEq,lenEq,sy,eq] at shape
    have tag : (if (t.card:ℤ)-units t = 22 then (20:ℤ) else 24) =
        (if (Swing.mids rev t).card = 22 then 20 else 24) := by split_ifs <;> omega
    rw [tag]
    apply triangle_pair sides d Finset.subset_union_left Finset.subset_union_right
      (prices rev (by omega)) col
    rcases shape with ⟨a,b,c,cap⟩|⟨a,b,c,cap⟩|⟨a,b,c,cap⟩
    · exact Or.inl ⟨by omega,by omega,by omega,cap⟩
    · exact Or.inr (Or.inl ⟨by omega,by omega,by omega,cap⟩)
    exact Or.inr (Or.inr ⟨by omega,by omega,by omega,cap⟩)
  · intro len size
    have := Swing.free_total rev s t
    have := free rev len W low size
    unfold y
    omega
  · intro small len
    have := Swing.free_total rev s t
    constructor
    · intro many
      have := three_free sides d Finset.subset_union_left Finset.subset_union_right
        (prices rev (by omega)) (m := 20) (by decide) (by omega) len
      omega
    intro many
    have := three_free sides d Finset.subset_union_left Finset.subset_union_right
      (prices rev (by omega)) (m := 21) (by decide) (by omega) len
    omega
  · intro room
    exact (pairsOK rev W low room).imp (fun a => le_trans a (add_le_add_left lost _))
  · rw [capEq,sy,sx]
    have b := (rounded_bill rev s t d (h.1 rev true)).trans boundK
    rw [← eq] at b
    exact b
  have paid := (saved_min d (extra rev) (h.1 rev true)).trans boundK
  rw [← eq] at paid
  rw [sub_add_eq_add_sub,add_right_comm]
  exact paid

end SquareFold.Units
