module

public import SquareFold.PriorTips

/-! Transfer the marker order to both head coordinates.
Each order comparison uses only its own reading's selected tips. -/
@[expose] public section
namespace SquareFold.Prior
open SquareHP Alignment SquareFold.Units

open Alignment.Match

variable {w : Word} {A B : Finset (Idx w)} {d : Disjoint A B} {h : units B < units A}
  {k : ℕ} {m : Offer} {u rev : Bool}

theorem anchor_center {x : ℤ} (i : m ∈ plan d h u k) (z : anchor rev m = .inl x) :
    x ∈ X rev (centers (chosen rev A)) := by
  rw [chosen_fix,chosen_coords]
  obtain ⟨⟨a,b⟩,p,q⟩ := List.mem_filterMap.mp i
  obtain ⟨l,r⟩ := List.of_mem_zip p
  have t := List.mem_rotate.mp r
  rw [marker_emit rev l t q] at z
  cases rev with
  | false =>
    have e : a.slot.center = x := route_center (u := u) (b := b.slot) z
    rw [← e]
    exact cell_x l
  | true =>
    have e : b.slot.center = x := route_center (u := !u) (b := a.slot) z
    rw [← e]
    exact cell_x t

theorem plan_spot (rev : Bool) (i : m ∈ plan d h u k) :
    Spot (X rev (centers (chosen rev A))) (X rev B) ((plan d h u k).map (anchor rev))
      (anchor rev m) (headAt rev m) := by
  have o := plan_source i
  by_cases a : rev = m.centerLeft
  · subst rev
    have r := o.shape
    by_cases e : m.insertion
    · rw [ite_eq_left e] at r
      have y : anchor m.centerLeft m = .inl (m.tip+1) := by simp [anchor,e]
      rw [y,Spot]
      refine ⟨anchor_center i y,Or.inr ?_⟩
      simp only [headAt,front,width,r,↓reduceIte,sub_zero,add_sub_cancel_right]
      exact ⟨trivial,plan_unused i e⟩
    rw [ite_eq_right e] at r
    simp only [anchor,e,↓reduceIte,Spot,headAt]
    refine ⟨o.partner,?_⟩
    simp only [front,width,r,Alignment.first]
    split <;> omega
  have g : anchor rev m = .inl m.center := by simp [anchor,a]
  rw [g,Spot]
  exact ⟨anchor_center i g,Or.inl (ite_eq_right a)⟩

theorem plan_turn (s : Sides A B) (d : Disjoint A B) (h : units B < units A)
    (u rev : Bool) (k : ℕ) : oneTurn (headAt rev) (plan d h u k) := by
  obtain ⟨M,r,p⟩ := plan_anchor_order d h u rev k
  refine ⟨M,r,p.imp_of_mem ?_⟩
  intro x y i j e
  have a := r.mem_iff.mpr i
  have b := r.mem_iff.mpr j
  exact spot_lt (chosen_sides s rev) (chosen_disjoint d rev) (plan_trace d h u rev k).space (List.mem_map_of_mem a)
    (List.mem_map_of_mem b) (plan_spot rev a) (plan_spot rev b) e

variable {w : Word} {A B : Finset (Idx w)} (s : Sides A B) (d : Disjoint A B)
  (h : units B < units A) (u : Bool) (k : ℕ)

include s in
theorem physical_turns :
    oneTurn left (plan d h u k) ∧ oneTurn right (plan d h u k) := by
  have a : headAt false = left := by
    funext m
    cases e : m.centerLeft <;> simp [headAt,left,e]
  have b : headAt true = right := by
    funext m
    cases e : m.centerLeft <;> simp [headAt,right,e]
  rw [← a,← b]
  exact ⟨plan_turn s d h u false k,plan_turn s d h u true k⟩

end SquareFold.Prior
