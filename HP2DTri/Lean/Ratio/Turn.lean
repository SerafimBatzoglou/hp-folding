module
public import Ratio.Score
public import Mathlib.Tactic.Abel

/-! Turn through the left elementary triangle of a mixed edge.
The other mixed edge has a canonical orientation as well. -/
@[expose] public section
namespace Ratio

abbrev Dart := Site × Site

def rot (d : Site) : Site := (d.1-d.2,d.1)
def inv (d : Site) : Site := (d.2,d.2-d.1)

theorem directions : ∀ d ∈ dirs, rot d ∈ dirs ∧ d - rot d ∈ dirs ∧
    rot d ≠ d ∧ d - rot d ≠ d ∧ rot d ≠ inv d := by decide +kernel

def turn (X : Finset Site) (e : Dart) : Dart :=
  if e.1 + rot e.2 ∈ X then (e.1 + rot e.2, e.2 - rot e.2)
  else (e.1, rot e.2)

def back (X : Finset Site) (e : Dart) : Dart :=
  if e.1 + inv e.2 ∈ X then (e.1 + inv e.2, e.2 - inv e.2)
  else (e.1, inv e.2)

theorem inv_rot (d : Site) : inv (rot d) = d := by
  ext <;> simp only [inv, rot]
  omega

theorem inv_diff (d : Site) : inv (d - rot d) = - rot d := by
  ext <;> simp only [inv, rot, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg] <;> omega

variable {X : Finset Site} {e : Dart}

theorem mem_boundary : e ∈ boundary X ↔ e.1 ∈ X ∧ e.2 ∈ dirs ∧ e.1 + e.2 ∉ X := by
  simp [boundary, and_assoc]

theorem turn_mem (h : e ∈ boundary X) : turn X e ∈ boundary X := by
  obtain ⟨hx,hd,hn⟩ := mem_boundary.mp h
  obtain ⟨hm,hp,-⟩ := directions _ hd
  rw [mem_boundary, turn]
  split
  · exact ⟨by assumption, hp, by simpa only [add_assoc,add_sub_cancel] using hn⟩
  · exact ⟨hx,hm,by assumption⟩

theorem back_turn (h : e ∈ boundary X) : back X (turn X e) = e := by
  obtain ⟨hx,_,hn⟩ := mem_boundary.mp h
  unfold turn
  split
  · simp only [back, inv_diff, add_neg_cancel_right, ite_eq_left hx, sub_neg_eq_add,
      sub_add_cancel]
  · simp only [back, inv_rot, ite_eq_right hn]

theorem turn_ne (h : e ∈ boundary X) : turn X e ≠ e := by
  obtain ⟨_,_,h₁,h₂,_⟩ := directions _ (mem_boundary.mp h).2.1
  intro he
  have := congrArg Prod.snd he
  unfold turn at this
  split at this
  · exact h₂ this
  · exact h₁ this

theorem shared (X : Finset Site) (e : Dart) :
    (turn X e).1 = e.1 ∨ (turn X e).1 + (turn X e).2 = e.1 + e.2 := by
  unfold turn
  split
  · right
    simp only [add_assoc, add_sub_cancel]
  · exact Or.inl rfl

theorem no_two_cycle (h : e ∈ boundary X) : turn X (turn X e) ≠ e := by
  intro he
  have b : turn X e = back X e := by
    rw [← back_turn (turn_mem h), he]
  have d := (directions _ (mem_boundary.mp h).2.1).2.2.2.2
  unfold turn back at b
  split at b <;> split at b <;> simp only [Prod.mk.injEq] at b
  · exact d (add_left_cancel b.1)
  · have z : rot e.2 = 0 := add_left_cancel (b.1.trans (add_zero _).symm)
    exact zero_not_dir (z ▸ (directions _ (mem_boundary.mp h).2.1).1)
  · have z : inv e.2 = 0 := add_left_cancel (b.1.symm.trans (add_zero _).symm)
    exact (directions _ (mem_boundary.mp h).2.1).2.2.1 (by simpa [z] using b.2)
  · exact d b.2

end Ratio
