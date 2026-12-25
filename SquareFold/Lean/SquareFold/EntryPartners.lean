module

public import SquareFold.EntryLength

/-! Two tips in one reading are never two steps apart.
This applies also to an inserted tip of a discarded double. -/
@[expose] public section
namespace SquareFold.Alignment
open SquareHP SquareFold.Units Match

theorem tips_skip {T : Finset ℤ} {a b : ℤ} (i : a ∈ tips T) (j : b ∈ tips T) : b ≠ a+2 := by
  rintro rfl
  obtain ⟨p,q⟩ := Finset.mem_sdiff.mp i
  obtain ⟨r,t⟩ := Finset.mem_sdiff.mp j
  exact q ((criterion _ _).mpr ⟨p,r,t⟩)

variable {w : Word} {A B : Finset (Idx w)} {x y : Offer}

theorem consistent_tip {d : Disjoint A B} {h : units B < units A} {u : Bool} {k : ℕ}
    (s : Sides A B) (i : x ∈ plan d h u k) (j : y ∈ plan d h u k)
    (e : x.centerLeft = y.centerLeft) (t : x.tip = y.tip) : front x = front y := by
  have a := (plan_origin s i).rule
  have b := (plan_origin s j).rule
  by_cases p : x.insertion
  · by_cases q : y.insertion
    · rw [ite_eq_left p] at a
      rw [ite_eq_left q] at b
      simp [front,width,a.1,b.1,t]
    exact (plan_unused i p (List.mem_map.mpr ⟨y,j,by simp [anchor,e,q,t]⟩)).elim
  by_cases q : y.insertion
  · exact (plan_unused j q (List.mem_map.mpr ⟨x,i,by simp [anchor,e,p,t]⟩)).elim
  rw [ite_eq_right p,e,t] at a
  rw [ite_eq_right q] at b
  rw [front,front,width,width,a,b,t]

theorem partner_entry (s : Sides A B) (a : Origin A B x) (b : Origin A B y)
    (e : x.centerLeft = y.centerLeft) (co : x.tip = y.tip → front x = front y) :
    drift (Sites.period w) (front x) x.tip (front y) % 2 = 0 ∧
    (if y.singleton then 4 else 2) ≤ drift (Sites.period w) (front x) x.tip (front y) := by
  have j := b.tipSite
  have p := b.partner
  have t := b.head
  rw [← e] at j p t
  refine ⟨?_,?_⟩
  · rw [drift_parity]
    exact s.partners t a.partner
  apply drift_bound a.partner t (by split; all_goals omega)
  intro g
  have ne : x.tip ≠ y.tip := fun eq => g.ne (co eq)
  have l := s.partners p a.partner
  have c := tips_skip a.tipSite j
  have f := tips_skip j a.tipSite
  unfold front width at g ⊢
  split_ifs at * <;> omega

theorem same_rule (s : Sides A B) (a : Origin A B x) (b : Origin A B y)
    (e : x.centerLeft = y.centerLeft) (p : y.charge ≤ startPrice y)
    (co : x.tip = y.tip → front x = front y) :
    Entry (Sites.period w) x y := by
  have c := b.centerSite
  rw [← e] at c
  obtain ⟨f,l⟩ := center_entry s a.centerSite c
  obtain ⟨g,r⟩ := partner_entry s a b e co
  obtain ⟨u,v⟩ := same_entries (Sites.period w) e
  simp only [Entry,e,↓reduceIte]
  rw [u,v]
  exact ⟨f,g,l,r,p⟩

end SquareFold.Alignment
