module

public import SquareFold.HeadMove

/-! Identify the physical first-site coordinate attached to
each emitted marker, then apply strict order transfer. -/
@[expose] public section
namespace SquareFold.Alignment
open SquareHP SquareFold.Units Match

def headAt (rev : Bool) (m : Offer) :=
  if rev = m.centerLeft then front m else m.center

theorem route_center {u : Bool} {a b : Column} {x : ℤ} (e : route u a b = .inl x) :
    a.center = x := by
  unfold route at e
  split at e
  · exact Sum.inl.inj e
  split at e
  · exact Sum.inl.inj e
  contradiction

variable {w : Word} {A B : Finset (Idx w)} {d : Disjoint A B} {h : units B < units A}
  {k : ℕ} {m : Offer} {u rev : Bool}

theorem anchor_center {x : ℤ} (i : m ∈ plan d h u k) (z : anchor rev m = .inl x) :
    x ∈ X rev (centers A) := by
  obtain ⟨⟨a,b⟩,p,q⟩ := List.mem_filterMap.mp i
  obtain ⟨l,r⟩ := List.of_mem_zip p
  have t := List.mem_rotate.mp r
  rw [marker_emit rev l t q] at z
  cases rev with
  | false =>
    have e : a.slot.center = x := route_center (u := u) (b := b.slot) z
    rw [← e]
    exact cell_center l
  | true =>
    have e : b.slot.center = x := route_center (u := !u) (b := a.slot) z
    rw [← e]
    exact cell_center t

theorem plan_spot (s : Sides A B) (rev : Bool) (i : m ∈ plan d h u k) :
    Spot (X rev (centers A)) (X rev B) ((plan d h u k).map (anchor rev))
      (anchor rev m) (headAt rev m) := by
  have o := plan_origin s i
  by_cases a : rev = m.centerLeft
  · subst rev
    have r := o.rule
    by_cases e : m.insertion
    · rw [ite_eq_left e] at r
      have y : anchor m.centerLeft m = .inl (m.tip+1) := by simp [anchor,e]
      rw [y,Spot]
      refine ⟨anchor_center i y,Or.inr ?_⟩
      simp only [headAt,front,width,r.1,↓reduceIte,sub_zero,add_sub_cancel_right]
      exact ⟨trivial,plan_unused i e⟩
    rw [ite_eq_right e] at r
    simp only [anchor,e,↓reduceIte,Spot,headAt]
    refine ⟨o.tipSite,?_⟩
    simp only [front,width,r,first]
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
  exact spot_lt s d (plan_trace d h u rev k).space (List.mem_map_of_mem a)
    (List.mem_map_of_mem b) (plan_spot s rev a) (plan_spot s rev b) e

end SquareFold.Alignment
