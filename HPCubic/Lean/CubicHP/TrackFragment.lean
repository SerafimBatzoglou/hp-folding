module

public import CubicHP.TrackJob

/-! A charged block is an uninterrupted slice of one optimizer move.
Both cuts are literal cuts at the track endpoints, and the last
center is included even if its bonus belongs to the next move. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit.Job
noncomputable section

structure Fragment (d : Job) (r : ℕ) : Prop where
  bound : r+d.width ≤ d.group.length
  left : r = 0 ∨ d.a = 0
  right : r+d.width = d.group.length ∨ d.z = d.n-1
  inside : ∀ i ≤ d.width, r+i < d.group.length → d.group[r+i]? = some (d.mark (d.a+i))
  finish : r+d.width = d.group.length →
    (d.mark d.z).rank = d.base+d.op.width ∧ (d.mark d.z).dummy = false ∧
      (d.mark d.z).owner = d.owner+1

variable {d : Job} {k r c : ℕ}

namespace Live
variable (h : d.Live)
include h

theorem no_left_skip (first : d.items[k+r]? = some (d.mark d.a))
    (m : r < d.group.length) (e : ∀ j < d.group.length, d.items[k+j]? = d.group[j]?) :
    r = 0 ∨ d.a = 0 := by
  have := h.endpoints
  by_cases l : d.a = 0
  · exact Or.inr l
  left
  by_contra! u
  have q : (originals d.w d.t d.v d.o)[k+(r-1)+1]? =
      some (material d.w d.t d.v d.o d.b (d.a-1+1)) := by
    rw [show k+(r-1)+1 = k+r by omega,show d.a-1+1=d.a by omega]
    exact first
  have p : d.items[k+(r-1)]? = some (d.mark (d.a-1)) :=
    h.use.retreat (show d.a-1+1 < d.n by omega) q
  rw [e _ (by omega)] at p
  exact h.left_boundary (by omega) (group_owner (List.mem_of_getElem? p))

theorem consecutive (first : d.items[k+r]? = some (d.mark d.a))
    (m : r < d.group.length)
    (endpt : d.items[k+d.group.length]? = some ⟨d.base+d.op.width,d.owner+1,false,c⟩)
    (i : ℕ) (l : i ≤ d.width) :
    r+i ≤ d.group.length ∧ d.items[k+(r+i)]? = some (d.mark (d.a+i)) := by
  have := h.endpoints
  have bound := (List.getElem?_eq_some_iff.mp endpt).choose
  change i ≤ d.z-d.a at l
  induction i with
  | zero => exact ⟨m.le,first⟩
  | succ i ih =>
    obtain ⟨u,v⟩ := ih (by omega)
    have t : r+i < d.group.length := by
      by_contra! a
      rw [show r+i = d.group.length by omega,endpt] at v
      have y := h.owned (by omega : d.a ≤ d.a+i) (by omega)
      rw [← Option.some.inj v] at y
      exact (Nat.succ_ne_self d.owner) y
    refine ⟨by omega,?_⟩
    rw [show k+(r+i.succ) = k+(r+i)+1 by omega, show d.a+i.succ = d.a+i+1 by omega]
    exact h.use.advance (show d.a+i+1 < d.n by omega) v
      (show k+(r+i)+1 < d.items.length by omega)

theorem fragment : ∃ r, d.Fragment r := by
  obtain ⟨k,c,e,endpt⟩ := h.locate
  obtain ⟨r,m⟩ := List.mem_iff_getElem?.mp h.first_in
  have x := (List.getElem?_eq_some_iff.mp m).choose
  have first := (e r x).trans m
  have a := h.consecutive first x endpt
  obtain ⟨b,u⟩ := a d.width le_rfl
  have := h.endpoints
  have z : d.a + d.width = d.z := by unfold width; omega
  rw [z] at u
  refine ⟨r,b,h.no_left_skip first x e,?_,?_,?_⟩
  · rcases b.eq_or_lt with l|l
    · exact Or.inl l
    rw [e _ l] at u
    exact Or.inr (by
      by_contra! p
      exact h.right_boundary (by omega) (group_owner (List.mem_of_getElem? u)))
  · intro i l v
    exact (e _ v).symm.trans (a _ l).2
  intro v
  rw [v,endpt] at u
  rw [← Option.some.inj u]
  exact ⟨rfl,rfl,rfl⟩

end Live
end
end CubicHP.Ratio.Frontier.Interval.Edit.Job
