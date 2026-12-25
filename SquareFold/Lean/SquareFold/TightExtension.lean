module

public import SquareFold.DozenExtension
public import SquareFold.CloseYPair
public import SquareFold.CloseSites
public import SquareFold.CloseTable
public import SquareFold.TightTurnAccept

/-! Transfer the odd target to the concrete bins. The remaining geometric
obligations are explicit in TightGroups, with no mark-price parameters. -/
@[expose] public section
namespace SquareFold.Units
open SquareHP Middle Large Swing.Arcs
variable {w : Word} {s t : Finset (Idx w)} {v W : ℤ}

structure TightGroups (rev : Bool) (s t : Finset (Idx w)) : Prop where
  pair16 : (Swing.mids rev t).card = 16 → 32 ≤ units s →
    PairLimit (lengthsX rev s t) (Swing.lost s t+13)
  pair16' : (Swing.mids rev t).card = 16 → 31 ≤ units s →
    PairLimit (lengthsX rev s t) (Swing.lost s t+15)
  pair15 : (Swing.mids rev t).card = 15 → 32 ≤ units s →
    PairLimit (lengthsX rev s t) (Swing.lost s t+17)
  three15 : (Swing.mids rev t).card = 15 → 32 ≤ units s → (lengthsX rev s t).length = 3 →
    (Swing.free rev s t).card ≤ 20
  three16 : (Swing.mids rev t).card = 16 → 31 ≤ units s → (lengthsX rev s t).length = 3 →
    (Swing.free rev s t).card ≤ 17
  joint : (Swing.mids rev t).card = 16 → 32 ≤ units s →
    Parts (lengthsX rev s t) (4+Swing.lost s t) ∨ Parts (lengthsY rev s t) (8+(2*(units t:ℤ)-t.card))

def TightGeometry : Prop :=
  ∀ {w : Word} {s t : Finset (Idx w)} {rev : Bool},
    Alignment.Sides s t → Disjoint s t → Swing.Near.Low (Sites.board rev (s ∪ t)) 12 →
    TightGroups rev s t

def TightPrices (s t : Finset (Idx w)) (v : ℤ) : Prop :=
  ∀ rev, v < 25 → Swing.Near.Low (Sites.board rev (s ∪ t)) 12

theorem tight_witness (w : Word) (c : ℕ) :
    ∃ f : Fold w, TightPrices (arms w c).1 (arms w c).2 (score c f) := by
  have un : (arms w c).1 ∪ (arms w c).2 = selected w c := by
    unfold arms selected
    dsimp only
    split
    · rfl
    exact Finset.union_comm _ _
  have each (rev : Bool) :
      ∃ f : Fold w, score c f < 25 → Swing.Near.Low (Sites.board rev (selected w c)) 12 := by
    obtain ⟨f,h⟩ := Swing.Near.witness (Sites.board rev (selected w c)) 12
    refine ⟨Drawing.restoreWalk rev f,fun low => h ?_⟩
    unfold score at low
    rw [Drawing.restore_paid] at low
    change (paid f (Drawing.readSites rev (selected w c)):ℤ) < 2*(12:ℤ)+1
    omega
  obtain ⟨f,h⟩ := each false
  obtain ⟨g,k⟩ := each true
  refine ⟨selectFold c f g,fun rev low => ?_⟩
  rw [un]
  rw [select_score] at low
  cases rev
  · exact h (by omega)
  exact k (by omega)

theorem tight_x {rev : Bool} {H L : ℤ} (sides : Alignment.Sides s t)
    (d : Disjoint s t) (near : W ≤ 25 → Swing.Near.Low (Sites.board rev (s ∪ t)) 12)
    (lost : Swing.lost s t ≤ L) (bound : Parts (lengthsX rev s t) H) :
    Parts (lengthsX rev s t) (tightTurnCap W (units s) H (t.card-units t) L) := by
  refine ⟨bound.pos,?_⟩
  intro a mem
  have u := bound.cap a mem
  obtain ⟨i,j,rfl⟩ := List.mem_map.mp mem
  rw [Finset.mem_sort] at j
  have mc := Swing.mid_count rev t
  unfold tightTurnCap
  split_ifs
  all_goals try exact u
  all_goals
    apply le_min u
    obtain ⟨b,c,e,f⟩ := close_peak sides d Finset.subset_union_left Finset.subset_union_right
      (near (by omega)) (Finset.mem_filter.mp j).1 (by omega)
  · exact (b (by omega) (by omega)).trans (add_le_add_right lost _)
  · exact (c (by omega) (by omega)).trans (add_le_add_right lost _)
  · exact (e (by omega) (by omega)).trans (add_le_add_right lost _)
  exact (f (by omega) (by omega)).trans (add_le_add_right lost _)

theorem tight_pair {rev : Bool} {L : ℤ} (groups : W ≤ 25 → TightGroups rev s t)
    (lost : Swing.lost s t ≤ L)
    (prev : PairLimit (lengthsX rev s t) (Swing.lost s t + Swing.allowance W (t.card-units t))) :
    PairLimit (lengthsX rev s t) (L + tightTurnPair W (units s) (t.card-units t)) := by
  have mc := Swing.mid_count rev t
  unfold tightTurnPair
  split_ifs
  · have := (groups (by omega)).pair16 (by omega) (by omega)
    exact (List.Pairwise.and prev this).imp (by intro a b i; omega)
  · have := (groups (by omega)).pair16' (by omega) (by omega)
    exact (List.Pairwise.and prev this).imp (by intro a b i; omega)
  · have := (groups (by omega)).pair15 (by omega) (by omega)
    exact (List.Pairwise.and prev this).imp (by intro a b i; omega)
  exact List.Pairwise.imp (fun a => le_trans a (add_le_add_left lost _)) prev

theorem tight_extension (geom : TightGeometry) (six : SixPrices s t v) (pairsOK : Swing.PairPrices s t v)
    (prices : TightPrices s t v) :
    Extension (tightTurnCut W) s t v W := by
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
  have near (small : W ≤ 25) := prices rev (by omega : v < 25)
  have groups (small : W ≤ 25) := geom sides d (near small)
  have col {c : ℤ} (orig : Parts (lengthsY rev s t) c) :
      Parts (lengthsY rev s t)
        (if W ≤ 25 ∧ (t.card:ℤ)-units t = 17 ∧ 31 ≤ (units s:ℤ)
         then min c (8+(2*(units t:ℤ)-t.card)) else c) := by
    split
    · rename_i hit
      have k := close_single sides d Finset.subset_union_left Finset.subset_union_right
        (near hit.1) (by omega) (by omega) (by decide) gap_limits.1
      exact ⟨orig.pos,fun a i => le_min (orig.cap a i) (by have := k.cap a i; omega)⟩
    exact orig
  refine tight_accept _ _ (apart_arms rev s t d) eq num nx singles bound ?_ e f ?_ gap ?_ old ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [capEq,lenEq,eq]
    exact col py
  · rw [capEq,sy,sx]
    exact (even_bill rev s t d (h.1 rev false)).trans boundK
  · rw [sy]
    have := Arc.reverse_gap rev d sides (by omega)
    unfold F
    omega
  · rw [capEq]
    exact tight_x sides d near lost bound
  · rw [capEq,sy]
    intro c parts high
    obtain ⟨small,shape,cap⟩ := high
    let J := Parts.colJ (units s) (t.card-units t)
    have val : J = 7 ∨ J = 8 := by unfold J Parts.colJ; split <;> simp
    have size : TwoBounds (Swing.mids rev t).card (units s) J.toNat := by
      unfold TwoBounds J Parts.colJ
      split <;> omega
    have := close_y_pair sides d Finset.subset_union_left Finset.subset_union_right
      (near small) parts size (by change c ≤ 2*J at cap; omega)
    change PairLimit _ (2*J+_ - _)
    convert this using 1
    omega
  · rw [capEq]
    change W ≤ 25 → (lengthsX rev s t).length = 3 →
      (y = 15 → 32 ≤ (units s:ℤ) → E ≤ min (x-p.g) (x-(q-l+1)/2)+20) ∧
      (y = 16 → 31 ≤ (units s:ℤ) → E ≤ min (x-p.g) (x-(q-l+1)/2)+17)
    intro small len
    have := Swing.free_total rev s t
    constructor
    · intro n big
      have := (groups small).three15 (by omega) (by omega) len
      omega
    intro n big
    have := (groups small).three16 (by omega) (by omega) len
    omega
  · rw [capEq]
    intro room
    exact tight_pair groups lost (pairsOK rev W low room)
  · rw [capEq]
    intro small n big
    exact ((groups small).joint (by omega) (by omega)).imp_left
      (fun a => a.raising (add_le_add_right lost _))
  · rw [capEq,sy,sx]
    have b := (rounded_bill rev s t d (h.1 rev true)).trans boundK
    rw [← eq] at b
    exact b
  have paid := (saved_min d (extra rev) (h.1 rev true)).trans boundK
  rw [← eq] at paid
  rw [sub_add_eq_add_sub,add_right_comm]
  exact paid

end SquareFold.Units
