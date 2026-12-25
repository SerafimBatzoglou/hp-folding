module

public import SquareFold.PriorSame

/-! Switching roles stays within the same signed reading on each
side. Derive the allowed distances from its own marker separation. -/
@[expose] public section
namespace SquareFold.Prior
open SquareHP Alignment SquareFold.Units

open Alignment.Match

variable {w : Word} {A B : Finset (Idx w)} {d : Disjoint A B} {h : units B < units A}
  {k : ℕ} {u : Bool} {x y : Offer}

theorem marker_inj (rev : Bool) (i : x ∈ plan d h u k) (j : y ∈ plan d h u k)
    (q : anchor rev x = anchor rev y) : x = y := by
  obtain ⟨M,r,p⟩ := (plan_trace d h u rev k).order
  have n := r.nodup_iff.mpr (List.Nodup.of_map site (List.pairwise_map.mpr p).nodup)
  exact (List.nodup_map_iff_inj_on (List.Nodup.of_map _ n)).mp n _ i _ j q

theorem switch_partner (s : Sides A B) (i : x ∈ plan d h u k) (j : y ∈ plan d h u k)
    (e : x.centerLeft ≠ y.centerLeft) :
    let v := entryY (Sites.period w) x y
    v%2 = 1 ∧ 3 ≤ v ∧ (y.insertion = false → y.singleton → 5 ≤ v) := by
  let n := Sites.period w
  have a := (plan_source i).centerSite
  have b := plan_source j
  rw [Bool.not_eq_iff.mpr e] at a
  have l : anchor y.centerLeft x = .inl x.center := by simp [anchor,Ne.symm e]
  have c : Sum.inl x.center ∈ (plan d h u k).map (anchor y.centerLeft) :=
    List.mem_map.mpr ⟨x,i,l⟩
  have g : front y ≤ y.tip := by unfold front width; split <;> omega
  have r : y.tip-2 ≤ front y := by unfold front width; split <;> omega
  have f : entryY n x y = drift n x.center x.center (front y) := (switched_entries n e).2
  change entryY n x y % 2 = 1 ∧ _
  refine ⟨?_,?_⟩
  · have z := (chosen_sides s _).opposite a b.head
    rw [f,drift_parity]
    omega
  by_cases t : y.insertion
  · have q : anchor y.centerLeft y = .inl (y.tip+1) := by simp [anchor,t]
    have m := anchor_center j q
    refine ⟨?_,by simp [t]⟩
    rw [show entryY (Sites.period w) x y = _ from f]
    apply drift_bound a b.head (by omega)
    intro p
    have := (chosen_sides s _).spaced _ _ a _ m (by omega)
    have z := b.shape
    rw [ite_eq_left t] at z
    rw [front,width,ite_eq_left z] at *
    omega
  have q : anchor y.centerLeft y = .inr y.tip := by simp [anchor,t]
  have z : Sum.inr y.tip ∈ (plan d h u k).map (anchor y.centerLeft) :=
    List.mem_map.mpr ⟨y,j,q⟩
  have space := marker_distance (chosen_sides s _) (chosen_disjoint d _) (plan_trace d h u y.centerLeft k).space a b.partner c z
  constructor
  · rw [show entryY (Sites.period w) x y = _ from f]
    apply drift_bound a b.head (by omega)
    intro p
    have := space (by omega)
    omega
  intro _ m
  rw [show entryY (Sites.period w) x y = _ from f]
  apply drift_bound a b.head (by omega)
  rw [front,width,ite_eq_left m]
  omega

theorem switch_center (s : Sides A B) (i : x ∈ plan d h u k) (j : y ∈ plan d h u k)
    (e : x.centerLeft ≠ y.centerLeft) :
    let v := entryX (Sites.period w) x y
    v%2 = 1 ∧ 1 ≤ v ∧ (v = 1 → y.center = x.tip+1 ∧ x.insertion = false) := by
  have a := plan_source i
  have b := (plan_source j).centerSite
  rw [Bool.not_eq_iff.mpr (Ne.symm e)] at b
  have l : anchor x.centerLeft y = .inl y.center := by simp [anchor,e]
  have z := (chosen_sides s _).opposite b a.partner_mem
  have g : front x ≤ x.tip := by unfold front width; split <;> omega
  have r : x.tip-2 ≤ front x := by unfold front width; split <;> omega
  simp only [(switched_entries (Sites.period w) e).1]
  refine ⟨by rw [drift_parity]; exact z,?_⟩
  have wrap := wrap_length a.partner_mem b
  unfold drift
  split
  · rename_i p
    by_cases t : x.insertion
    · have q : anchor x.centerLeft x = .inl (x.tip+1) := by simp [anchor,t]
      have m := anchor_center i q
      have ne : x.tip+1 ≠ y.center := by
        intro a
        rw [a] at q
        exact e (congrArg Match.centerLeft (marker_inj _ i j (q.trans l.symm)))
      have u := a.shape
      rw [ite_eq_left t] at u
      rw [front,width,ite_eq_left u] at p
      have := (chosen_sides s _).spaced _ _ m _ b (by omega)
      omega
    have q : anchor x.centerLeft x = .inr x.tip := by simp [anchor,t]
    have f := room_step (disjoint (chosen_disjoint d x.centerLeft) x.centerLeft) (plan_trace d h u x.centerLeft k).space
      b a.partner (List.mem_map.mpr ⟨y,j,l⟩) (List.mem_map.mpr ⟨x,i,q⟩)
    have v : x.insertion = false := Bool.eq_false_iff.mpr t
    exact ⟨by omega,fun _ => ⟨by omega,v⟩⟩
  omega

theorem entry_of_prices (s : Sides A B) (i : x ∈ plan d h u k) (j : y ∈ plan d h u k)
    (l : Discount x y) (r : Paired x y) : Entry (Sites.period w) x y := by
  have a := plan_source i
  have b := plan_source j
  have q := offers_start j
  by_cases e : x.centerLeft = y.centerLeft
  · exact same_rule s a b e q (consistent_tip i j e)
  obtain ⟨px,lx,c⟩ := switch_center s i j e
  obtain ⟨py,ly,f⟩ := switch_partner s i j e
  simp only [Entry,e,↓reduceIte]
  refine ⟨px,py,lx,ly,?_⟩
  by_cases t : y.insertion
  · obtain ⟨_,_,g⟩ := List.mem_filterMap.mp j
    have z := insert_limit g t
    by_cases v : 1 < y.charge
    · have w1 := r t v
      have a1 : front x < y.center := by unfold front width; split <;> omega
      have a2 : entryX (Sites.period w) x y = 1 := by
        rw [(switched_entries _ e).1,drift,ite_eq_left a1,w1]
        omega
      unfold switchPrice
      split_ifs <;> omega
    unfold switchPrice
    split_ifs <;> omega
  have u := Bool.eq_false_iff.mpr t
  unfold startPrice at q
  unfold switchPrice
  split
  · rename_i m
    rw [ite_eq_left m] at q
    have := f u m
    split
    · rename_i v
      exact l e u m (c v).2 (c v).1
    split <;> omega
  split at q <;> omega

end SquareFold.Prior
