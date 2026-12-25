module

public import CubicHP.TrackDispatch

/-! Catalogue facts for charging. Each main anchor is one of the
first two surviving positions, and every optional direct credit
ends in a mask forcing a long outgoing interval. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval
open Opt

variable {ms s : Stream} {i : ℕ}

theorem Match.size (m : Match ms s) : ms.length = s.length := by
  induction m <;> simp_all

theorem Match.test (m : Match ms s) (u : i < s.length) :
    Hit (entry ms i) (entry s i) := by
  induction m generalizing i with
  | nil => simp at u
  | cons a b ih =>
    cases i with
    | zero => exact a
    | succ i =>
      simp only [entry,List.getElem?_cons_succ]
      exact ih (Nat.lt_of_succ_lt_succ u)

namespace Edit

theorem recipe_anchor (k : ℕ) : (recipe k).anchor = 0 ∨
    (recipe k).anchor = 1 ∧ (recipe k).deleted = [] := by
  have v : ∀ i : Fin 163, (recipe i.val).anchor = 0 ∨
      (recipe i.val).anchor = 1 ∧ (recipe i.val).deleted = [] := by decide +kernel
  rw [← cap_recipe]
  exact v ⟨_,by omega⟩

theorem direct_recipe {k : ℕ} (h : (recipe k).direct) :
    (recipe k).anchor = 0 ∧ (recipe k).padLong = false ∧ 8 < k ∧
    entry (masks k) ((masks k).length-1) = 393664 := by
  have l : k < 162 := by
    by_contra! b
    rw [← cap_recipe,Nat.min_eq_left b] at h
    contradiction
  have v : ∀ i : Fin 162, (recipe i.val).direct →
      (recipe i.val).anchor = 0 ∧ (recipe i.val).padLong = false ∧ 8 < i.val ∧
      entry (masks i.val) ((masks i.val).length-1) = 393664 := by decide +kernel
  exact v ⟨k,l⟩ h

namespace Job
noncomputable section

variable {d : Job} {r : ℕ} (h : d.Known r)
include h

theorem Known.mask_size (b : 8 < d.op.code) : (masks d.op.code).length = d.op.width :=
  (h.matches b).size.trans h.size

theorem Known.hit (b : 8 < d.op.code) (l : i < d.op.width) :
    Hit (entry (masks d.op.code) i) (entry d.stock (d.base+i)) := by
  rw [← d.atom_eq l]
  exact (h.matches b).test (by rwa [h.size])

theorem Known.outgoing (e : d.op.rule.direct) :
    Outgoing (entry d.stock (d.base+(d.op.width-1))) := by
  obtain ⟨_,_,b,y⟩ := direct_recipe (k := d.op.code) e
  rw [h.mask_size b] at y
  have u : 0 < d.op.width := h.batch.pos
  have t := h.hit b (show d.op.width-1 < d.op.width by omega)
  rw [y] at t
  have a : ∀ j : Fin 19, Hit 393664 j.val → Outgoing j.val := by
    unfold Hit; decide
  exact a ⟨_,Nat.lt_succ_of_le (row_small d.w d.o d.rev _)⟩ t

end
end Job
end Edit
end CubicHP.Ratio.Frontier.Interval
