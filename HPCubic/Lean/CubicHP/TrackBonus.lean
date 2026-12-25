module

public import CubicHP.TrackMask

/-! The edited offsets with positive bonus are exactly accounted
for by the early anchor and the optional final direct gap. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit.Action

variable {a : Action} {k m i j : ℕ} {p q : Slot}

theorem key_lt (x : (a.slots k m)[i]? = some p) (y : (a.slots k m)[j]? = some q)
    (l : i < j) : p.key < q.key := by
  obtain ⟨u,rfl⟩ := List.getElem?_eq_some_iff.mp x
  obtain ⟨v,rfl⟩ := List.getElem?_eq_some_iff.mp y
  exact (a.order k m).rel_getElem_of_lt u v l

theorem same_key (x : (a.slots k m)[i]? = some p) (y : (a.slots k m)[j]? = some q)
    (e : p.key = q.key) : i = j := by
  rcases lt_trichotomy i j with l|l|l
  · exact False.elim ((key_lt x y l).ne e)
  · exact l
  exact False.elim ((key_lt y x l).ne e.symm)

theorem OK.anchor_slot (v : a.OK) (k m : ℕ) :
    (a.slots k m)[a.rule.anchor]? =
      some ⟨k+a.rule.anchor,m,false,a.credit a.rule.anchor⟩ := by
  have b : a.rule.anchor < a.width := v.fits.2.2.2.1
  rcases (show a.rule.anchor = 0 ∨ a.rule.anchor = 1 ∧ a.rule.deleted = [] from
      recipe_anchor a.code) with e|⟨_,d⟩
  · rw [e,Nat.add_zero]
    exact v.first_slot k m
  have s : a.survivors = List.range a.width := by simp [survivors,d]
  unfold Action.slots
  rw [s,List.getElem?_append_left (by simpa using b),List.getElem?_map,
    List.getElem?_range b]
  rfl

theorem OK.last_real (v : a.OK) (x : (a.slots k m)[i]? = some p)
    (d : a.rule.direct) (t : p.rank = k+(a.width-1)) :
    i+1 = (a.slots k m).length := by
  have n := (List.getElem?_eq_some_iff.mp x).choose
  by_contra! b
  have l : i+1 < (a.slots k m).length := by omega
  let q := (a.slots k m)[i+1]
  have u : (a.slots k m)[i+1]? = some q := List.getElem?_eq_getElem l
  have y := key_lt x u (by omega)
  have w := (window v k m (List.mem_of_getElem? u)).2.1
  have c : q.cost = 0 := by
    have h := List.mem_of_getElem? u
    have f : a.rule.padLong = false := (direct_recipe (k := a.code) d).2.1
    simp only [Action.slots,f,Bool.false_and,Bool.false_eq_true,↓reduceIte,List.append_nil] at h
    obtain ⟨_,_,eq⟩ := List.mem_map.mp h
    rw [← eq]; rfl
  unfold Slot.key at y
  omega

theorem OK.paid (v : a.OK) (x : (a.slots k m)[i]? = some p) (b : 0 < p.bonus) :
    (i = a.rule.anchor ∧ p.bonus = a.rule.bonus) ∨
    (a.rule.direct ∧ i+1 = (a.slots k m).length ∧ p.rank = k+(a.width-1) ∧
      p.dummy = false ∧ p.bonus = 1) := by
  have y := List.mem_of_getElem? x
  rcases List.mem_append.mp y with u|u
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp u
    change 0 < a.credit j at b
    by_cases e : j = a.rule.anchor
    · subst j
      refine Or.inl ⟨same_key x (v.anchor_slot k m) rfl,?_⟩
      change a.credit a.rule.anchor = _
      by_cases d : a.rule.direct
      · have := (v.fits.2.2.2.2.2.2.1 d).1
        simp [credit,show a.rule.anchor ≠ a.width-1 by omega]
      simp [credit,Bool.eq_false_iff.mpr d]
    have t : j = a.width-1 := by
      by_contra n
      simp [credit,n,e] at b
    have d : a.rule.direct := by
      by_contra n
      simp [credit,Bool.eq_false_iff.mpr n,e] at b
    exact Or.inr ⟨d,v.last_real x d (by simp [t]),by simp [t],rfl,by
      change a.credit j = 1
      unfold credit
      rw [ite_eq_right e,ite_eq_left t,d]; rfl⟩
  split at u
  · obtain rfl := List.mem_singleton.mp u
    exact False.elim (Nat.lt_irrefl _ b)
  cases u

end CubicHP.Ratio.Frontier.Interval.Edit.Action
