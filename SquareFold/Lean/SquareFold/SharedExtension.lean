module

public import SquareFold.SharedGeometry
public import SquareFold.SharedAccept
public import SquareFold.DozenExtension

/-! The close-turn witness and the shared excess comparison
at target 23. Both orientations are included. -/
@[expose] public section
namespace SquareFold.Units
open SquareHP Middle Large Swing.Arcs
variable {w : Word} {s t : Finset (Idx w)} {v W : ℤ}

def SharedPrices (s t : Finset (Idx w)) (v : ℤ) : Prop :=
  ∀ rev, v < 23 → Swing.Near.Low (Sites.board rev (s ∪ t)) 11

theorem shared_witness (w : Word) (c : ℕ) :
    ∃ f : Fold w, SharedPrices (arms w c).1 (arms w c).2 (score c f) := by
  have un : (arms w c).1 ∪ (arms w c).2 = selected w c := by
    unfold arms selected
    dsimp only
    split
    · rfl
    exact Finset.union_comm _ _
  have each (rev : Bool) :
      ∃ f : Fold w, score c f < 23 → Swing.Near.Low (Sites.board rev (selected w c)) 11 := by
    obtain ⟨f,h⟩ := Swing.Near.witness (Sites.board rev (selected w c)) 11
    refine ⟨Drawing.restoreWalk rev f,fun low => h ?_⟩
    unfold score at low
    rw [Drawing.restore_paid] at low
    change (paid f (Drawing.readSites rev (selected w c)):ℤ) < 2*(11:ℤ)+1
    omega
  obtain ⟨f,h⟩ := each false
  obtain ⟨g,k⟩ := each true
  refine ⟨selectFold c f g,fun rev low => ?_⟩
  rw [un]
  rw [select_score] at low
  cases rev
  · exact h (by omega)
  exact k (by omega)

theorem shared_extension (six : SixPrices s t v) (pairsOK : Swing.PairPrices s t v)
    (prices : SharedPrices s t v) :
    Extension (sharedCut W) s t v W := by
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
  refine shared_accept _ _ (apart_arms rev s t d) eq num nx singles bound ?_ e f ?_ gap ?_ old ?_ ?_ ?_ ?_ ?_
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
