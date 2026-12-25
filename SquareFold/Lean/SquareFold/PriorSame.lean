module

public import SquareFold.PriorTurns

/-! Same-role entries in a regrouped plan. The center and partner
in each comparison belong to the same readings as their predecessors. -/
@[expose] public section
namespace SquareFold.Prior
open SquareHP Alignment SquareFold.Units

open Alignment.Match

variable {w : Word} {A B : Finset (Idx w)} {x y : Offer}

theorem Source.partner_mem (i : Source A B x) : x.tip ∈ X x.centerLeft B :=
  (Finset.mem_sdiff.mp i.partner).1

theorem Source.centerSite (i : Source A B x) :
    x.center ∈ X (!x.centerLeft) (centers (chosen (!x.centerLeft) A)) := by
  rw [chosen_fix,chosen_coords]
  exact i.center

theorem consistent_tip {d : Disjoint A B} {h : units B < units A} {u : Bool} {k : ℕ}
    (i : x ∈ plan d h u k) (j : y ∈ plan d h u k)
    (e : x.centerLeft = y.centerLeft) (t : x.tip = y.tip) : front x = front y := by
  have a := (plan_source i).shape
  have b := (plan_source j).shape
  by_cases p : x.insertion
  · by_cases q : y.insertion
    · rw [ite_eq_left p] at a
      rw [ite_eq_left q] at b
      simp [front,width,a,b,t]
    exact (plan_unused i p (List.mem_map.mpr ⟨y,j,by simp [anchor,e,q,t]⟩)).elim
  by_cases q : y.insertion
  · exact (plan_unused j q (List.mem_map.mpr ⟨x,i,by simp [anchor,e,p,t]⟩)).elim
  rw [ite_eq_right p,e,t] at a
  rw [ite_eq_right q] at b
  rw [front,front,width,width,a,b,t]

theorem partner_entry (s : Sides A B) (a : Source A B x) (b : Source A B y)
    (e : x.centerLeft = y.centerLeft) (co : x.tip = y.tip → front x = front y) :
    drift (Sites.period w) (front x) x.tip (front y) % 2 = 0 ∧
    (if y.singleton then 4 else 2) ≤ drift (Sites.period w) (front x) x.tip (front y) := by
  have j := b.partner
  have p := b.partner_mem
  have t := b.head
  rw [← e] at j p t
  refine ⟨?_,?_⟩
  · rw [drift_parity]
    exact s.partners t a.partner_mem
  apply drift_bound a.partner_mem t (by split; all_goals omega)
  intro g
  have ne : x.tip ≠ y.tip := fun eq => g.ne (co eq)
  have l := s.partners p a.partner_mem
  have c := tips_skip a.partner j
  have f := tips_skip j a.partner
  unfold front width at g ⊢
  split_ifs at * <;> omega

theorem same_rule (s : Sides A B) (a : Source A B x) (b : Source A B y)
    (e : x.centerLeft = y.centerLeft) (p : y.charge ≤ startPrice y)
    (co : x.tip = y.tip → front x = front y) :
    Entry (Sites.period w) x y := by
  have c := b.centerSite
  rw [← e] at c
  obtain ⟨f,l⟩ := center_entry (chosen_sides s _) a.centerSite c
  obtain ⟨g,r⟩ := partner_entry s a b e co
  obtain ⟨u,v⟩ := same_entries (Sites.period w) e
  simp only [Entry,e,↓reduceIte]
  rw [u,v]
  exact ⟨f,g,l,r,p⟩

end SquareFold.Prior
