module

public import SquareFold.PairedSupply
public import SquareFold.WideArcAccept
public import SquareFold.WideArcPhysical
public import SquareFold.SingleExtension

/-! Apply the two-block bounds in the selected reading. -/
@[expose] public section
namespace SquareFold.Units
open SquareHP Middle Large
variable {w : Word} {s t : Finset (Idx w)} {v W : ℤ}

open Swing.Arcs

def WideArcPrices (s t : Finset (Idx w)) (v : ℤ) : Prop :=
  ∀ rev, v < 32 → Limited (Sites.board rev (s ∪ t)) 15

theorem wide_arc_witness (w : Word) (c : ℕ) :
    ∃ f : Fold w, WideArcPrices (arms w c).1 (arms w c).2 (score c f) := by
  have un : (arms w c).1 ∪ (arms w c).2 = selected w c := by
    unfold arms selected
    dsimp only
    split
    · rfl
    exact Finset.union_comm _ _
  have each (rev : Bool) :
      ∃ f : Fold w, score c f < 32 → Limited (Sites.board rev (selected w c)) 15 := by
    obtain ⟨f,h⟩ := limited_witness (Sites.board rev (selected w c)) 15
    refine ⟨Drawing.restoreWalk rev f,fun low => h ?_⟩
    unfold score at low
    rw [Drawing.restore_paid] at low
    change paid f (Drawing.readSites rev (selected w c)) < 32
    omega
  obtain ⟨f,h⟩ := each false
  obtain ⟨g,k⟩ := each true
  refine ⟨selectFold c f g,fun rev low => ?_⟩
  rw [un]
  rw [select_score] at low
  cases rev
  · exact h (by omega)
  exact k (by omega)

theorem wide_arc_extension (six : SixPrices s t v) (pairsOK : Swing.PairPrices s t v)
    (prices : WideArcPrices s t v) (triple : Swing.TriplePrices s t v) :
    Extension (wideArcCut W) s t v W := by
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
  refine wide_arc_accept _ _ (apart_arms rev s t d) eq num nx singles bound ?_ e f ?_ gap ?_ old ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [capEq,lenEq]
    rw [eq]
    exact py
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
    have pr := wide_peak sides d Finset.subset_union_left Finset.subset_union_right
      (prices rev (by omega)) j (by omega)
    exact (pr.2.2.2 (by omega) (by omega)).trans (add_le_add_right lost _)
  · intro small many big
    rw [capEq] at big
    apply bins_parts
    intro i j
    have pr := wide_peak sides d Finset.subset_union_left Finset.subset_union_right
      (prices rev (by omega)) j (by omega)
    exact (pr.2.2.1 (by omega) (by omega)).trans (add_le_add_right lost _)
  · intro small many big
    rw [capEq] at big
    apply bins_parts
    intro i j
    have pr := wide_peak sides d Finset.subset_union_left Finset.subset_union_right
      (prices rev (by omega)) j (by omega)
    exact (pr.2.1 (by omega) (by omega)).trans (add_le_add_right lost _)
  · intro small many big
    rw [capEq] at big
    apply bins_parts
    intro i j
    have pr := wide_peak sides d Finset.subset_union_left Finset.subset_union_right
      (prices rev (by omega)) j (by omega)
    exact (pr.1 (by omega) (by omega)).trans (add_le_add_right lost _)
  · intro small shape
    rw [capEq,lenEq,sy,eq] at shape
    apply wide_pair sides d Finset.subset_union_left Finset.subset_union_right
      (prices rev (by omega)) py
    rcases shape with ⟨a,b,c,cap⟩|⟨a,b,c,cap⟩
    · exact Or.inl ⟨by omega,by omega,by omega,cap⟩
    exact Or.inr ⟨by omega,by omega,by omega,cap⟩
  · intro len size
    have := Swing.free_total rev s t
    have := free rev len W low size
    unfold y
    omega
  · intro small many len
    have := Swing.free_total rev s t
    have := Swing.mid_count rev t
    have := triple rev (by omega) (by omega) len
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
