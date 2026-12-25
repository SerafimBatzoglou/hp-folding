module

public import CubicHP.TrackIncoming

/-! Extract the first incoming crossing and terminal short interval
from both the unbounded lead and its fixed two-interval variant. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval
open Opt

theorem Reset.last_short {s : Stream} (h : Reset s) :
    0 < s.length ∧ Short (entry s (s.length-1)) := by
  induction h with
  | now v => exact ⟨by simp,v⟩
  | @later a s _ _ ih =>
    refine ⟨by simp,?_⟩
    rw [List.length_cons,Nat.add_sub_cancel,entry,
      show s.length = (s.length-1)+1 by omega,List.getElem?_cons_succ]
    exact ih.2

theorem fixed_large {l h : Bool} {z : ℕ × ℕ} (e : z ∈ book l h) : 8 < z.1 := by
  have a : (book l h).all (fun p => decide (8 < p.1)) := by
    cases l <;> cases h <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp a _ e)

def specialAt (l h : Bool) (k : ℕ) : Pattern :=
  ((special l h)[k-1]?).getD ⟨0,0,[],false⟩

theorem special_pattern {l h : Bool} {p : Pattern} (e : p ∈ catalogue l h)
    (b : p.tag ≤ 8) : specialAt l h p.tag = p := by
  rcases List.mem_append.mp e with m|m
  · simp only [special,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  obtain ⟨z,v,rfl⟩ := List.mem_map.mp m
  exact False.elim ((fixed_large (List.mem_filter.mp v).1).not_ge b)

namespace Edit.Job
noncomputable section

def Lead (d : Job) := d.op.code = 1 ∨ d.op.code = 146

instance (d : Job) : Decidable d.Lead := by unfold Lead; infer_instance

variable {d : Job} {r k : ℕ} (h : d.Known r)
include h

theorem Known.special_rule (c : d.op.code = k) (b : k ≤ 8) :
    valid (specialAt d.table.1 d.table.2.1 k) d.atoms := by
  obtain ⟨p,m,v,u⟩ := h.pattern
  rw [← c,u] at b ⊢
  rwa [special_pattern m b]

theorem Known.lead_atoms (c : d.Lead) :
    entry d.atoms 0 ∈ [4,5,15] ∧ Short (entry d.atoms (d.op.width-1)) := by
  have size := h.size
  rcases c with e|e
  · have s := h.special_rule e (by decide)
    change scan true [fun x => [4,5,15].contains x] d.atoms at s
    obtain ⟨x,v,t,a,u⟩ := scan_cons s
    have l := (reset_iff.mp (show reset v from u)).last_short
    rw [t] at size ⊢
    simp only [List.length_cons] at size
    constructor
    · exact List.contains_iff_mem.mp a
    rw [entry,show d.op.width-1 = (v.length-1)+1 by omega,List.getElem?_cons_succ]
    exact l.2
  have m := h.matches (by omega)
  rw [e,show masks 146 = [32816,2] by decide +kernel] at m
  have y := m.size
  rw [size] at y
  have f : d.op.width = 2 := y.symm
  have p := m.test (show 0 < d.atoms.length by omega)
  have q := m.test (show 1 < d.atoms.length by omega)
  have w : ∀ j : Fin 19, Hit 32816 j.val → j.val ∈ [4,5,15] := by
    unfold Hit; decide
  have z : ∀ j : Fin 19, Hit 2 j.val → Short j.val := by
    unfold Hit Short; decide
  have small (i : ℕ) (l : i < d.op.width) : entry d.atoms i < 19 := by
    rw [d.atom_eq l]
    exact Nat.lt_succ_of_le (row_small d.w d.o d.rev _)
  rw [f]
  exact ⟨w ⟨_,small 0 (by omega)⟩ p,z ⟨_,small 1 (by omega)⟩ q⟩

end
end Edit.Job
end CubicHP.Ratio.Frontier.Interval
