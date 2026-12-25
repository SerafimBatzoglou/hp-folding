module

public import CubicHP.TrackBonus

/-! Locate both kinds of credit on a selected fragment. Any block
that still charges its main anchor starts at the full move's left end. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit.Job
open Finset
noncomputable section

def Main (d : Job) := 0 < d.a + d.op.rule.anchor

instance (d : Job) : Decidable d.Main := by unfold Main; infer_instance

structure FinalGap (d : Job) (r i : ℕ) : Prop where
  direct : d.op.rule.direct
  last : i+1 = d.width
  full : r+d.width = d.group.length
  real : (d.mark (d.a+i)).dummy = false
  rank : (d.mark (d.a+i)).rank = d.base+(d.op.width-1)
  unit : d.billAt i = 1

variable {d : Job} {r i : ℕ}

namespace Known
variable (h : d.Known r)
include h

theorem active : ∃ i < d.width, 0 < d.billAt i := by
  by_contra! y
  have l := h.live.active
  rw [h.charge,sum_eq_zero (fun i m => Nat.eq_zero_of_le_zero (y i (mem_range.mp m)))] at l
  omega

theorem paid (l : i < d.width) (p : 0 < d.billAt i) :
    (0 < d.a+i ∧ d.a+i+3 < d.n) ∧
    ((r = 0 ∧ i = d.op.rule.anchor ∧ d.billAt i = d.op.rule.bonus) ∨ d.FinalGap r i) := by
  have n := h.fragment.bound
  have m := h.fragment.inside i l.le (by omega)
  have v : 0 < d.a+i ∧ d.a+i+3 < d.n := by
    by_contra e
    rw [billAt,ite_eq_right e] at p
    omega
  have y : d.billAt i = (d.mark (d.a+i)).bonus := ite_eq_left v
  rw [y] at p
  have u : d.op.OK := h.batch.valid
  refine ⟨v,?_⟩
  rcases u.paid m p with ⟨x,e⟩ | ⟨b,w,q,f,t⟩
  · have a : d.op.rule.anchor = 0 ∨
        d.op.rule.anchor = 1 ∧ d.op.rule.deleted = [] := recipe_anchor d.op.code
    have := h.fragment.left
    exact Or.inl ⟨by omega,by omega,y.trans e⟩
  change r+i+1 = d.group.length at w
  exact Or.inr ⟨b,by omega,by omega,f,q,y.trans t⟩

theorem primary (v : d.Main) :
    r = 0 ∧ d.op.rule.anchor < d.width ∧ d.a+d.op.rule.anchor+3 < d.n := by
  obtain ⟨i,l,p⟩ := h.active
  obtain ⟨e,f⟩ := h.paid l p
  rcases f with ⟨_,_,_⟩|g
  · omega
  have a : d.op.rule.anchor = 0 := (direct_recipe (k := d.op.code) g.direct).1
  have := h.fragment.left
  unfold Main at v
  omega

theorem uncut (v : d.Main) (b : d.group.length ≤ d.op.rule.anchor+3) :
    d.width = d.group.length := by
  obtain ⟨e,_,m⟩ := h.primary v
  have := h.fragment.bound
  have := h.fragment.right
  have := h.live.add_width
  omega

theorem clipped (v : ¬d.Main) (l : i < d.width) (p : 0 < d.billAt i) :
    d.FinalGap r i := by
  obtain ⟨e,f⟩ := h.paid l p
  rcases f with ⟨_,a,_⟩|g
  · exact False.elim (v (by unfold Main; omega))
  exact g

theorem gross : d.localBoard.charge ≤ d.op.rule.gross := by
  rw [h.charge]
  let u := d.op.rule
  calc
    _ ≤ ∑ i ∈ range d.width, ((if i = u.anchor then u.bonus else 0) +
        (if i = d.width-1 then u.direct.toNat else 0)) := by
      apply sum_le_sum
      intro i l
      by_cases p : 0 < d.billAt i
      · rcases (h.paid (mem_range.mp l) p).2 with ⟨_,x,y⟩|g
        · exact Nat.le_trans (le_of_eq (y.trans (ite_eq_left x).symm)) (Nat.le_add_right _ _)
        have m : i = d.width-1 := by have := g.last; omega
        have t : u.direct.toNat = 1 := by change d.op.rule.direct.toNat = _; rw [g.direct]; rfl
        rw [ite_eq_left m,t,g.unit]
        omega
      omega
    _ ≤ u.gross := by
      rw [sum_add_distrib,sum_ite_eq',sum_ite_eq',Recipe.gross]
      split_ifs <;> omega

end Known
end
end CubicHP.Ratio.Frontier.Interval.Edit.Job
