module

public import SquareFold.PriorCaps

/-! Use actual H indices on each parity. The margin bound is
applied to the earliest used sites, including any restored member.
It protects the physical cut even at the extreme word indices. -/
@[expose] public section
namespace SquareFold.Prior
open SquareHP SquareFold.Units Alignment Alignment.Match
open SquareFold.Directed (Marks site_left site_right extraL extraR lastL)

variable {w : Word} {A B : Finset (Idx w)} {g : Gains} {m : Offer}
  {rev : Bool} {x y : ℤ}

theorem across (a : Sides A B) (i : x ∈ X rev A) (j : y ∈ X (!rev) B) :
    -Sites.period w+5 ≤ x+y ∧ x+y ≤ Sites.period w-5 ∧ (x+y)%2 = 1 := by
  obtain ⟨u,h,rfl⟩ := Finset.mem_image.mp i
  obtain ⟨v,t,rfl⟩ := Finset.mem_image.mp j
  obtain ⟨b,p,q⟩ := a
  have e := (mem_side.mp (p h)).2
  have f := (mem_side.mp (q t)).2
  have g := u.isLt
  have h := v.isLt
  cases b <;> cases rev <;> simp [evenIdx,coord,Sites.period] at e f ⊢ <;> omega

structure Physical (A B : Finset (Idx w)) (g : Gains) (m : Offer) : Prop where
  center : m.center ∈ X (!m.centerLeft) A
  earlier : 0 < g m → m.center-2 ∈ X (!m.centerLeft) A
  partner : m.tip ∈ X m.centerLeft B
  head : front m ∈ X m.centerLeft B
  plain : m.charge ≤ startPrice m
  bonus : g m ≤ if m.singleton then 1 else 2

theorem Physical.price (h : Physical A B g m) (s : Sides A B) : Price (Sites.period w) g m := by
  have c : m.center - back g m ∈ X (!m.centerLeft) A := by
    by_cases e : 0 < g m
    · simpa [back,useX,e] using h.earlier e
    simpa [back,useX,e] using h.center
  have i := across s c (by rw [Bool.not_not]; exact h.head : front m ∈ X (!(!m.centerLeft)) B)
  have j := across s h.center
    (by rw [Bool.not_not]; exact h.partner : m.tip ∈ X (!(!m.centerLeft)) B)
  exact ⟨i.1,j.2.1,j.2.2,h.plain,h.bonus⟩

theorem Physical.placed (h : Physical A B g m) (s : Sides A B) :
    Placed (Sites.board false (A ∪ B)) g m := by
  have a : A ⊆ A ∪ B := Finset.subset_union_left
  have b : B ⊆ A ∪ B := Finset.subset_union_right
  have c := h.center
  have p := h.partner
  have t := h.head
  have r := h.earlier
  refine ⟨h.price s,?_,?_⟩
  · cases e : m.centerLeft <;> rw [e] at c p t
    · refine ⟨?_,?_,?_,?_⟩ <;> simp [left,right,lastL,extraL,extraR,e]
      · exact site_left t b
      · exact site_right c a
      · rw [front,sub_add_cancel]
        exact site_left p b
      exact site_right c a
    refine ⟨?_,?_,?_,?_⟩ <;> simp [left,right,lastL,extraL,extraR,e]
    · exact site_left c a
    · exact site_right t b
    · exact site_left c a
    rw [front,show -width m + -(m.tip-width m) = -m.tip by omega]
    exact site_right p b
  intro pos
  cases e : m.centerLeft <;> rw [e] at r
  · rw [ite_eq_right (by decide)]
    exact site_right (r pos) a
  rw [ite_eq_left rfl]
  exact site_left (r pos) a

end SquareFold.Prior
