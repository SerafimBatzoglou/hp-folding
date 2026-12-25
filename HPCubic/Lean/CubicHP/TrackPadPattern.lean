module

public import CubicHP.TrackProbe

/-! A leading multi-H indirect crossing followed by either a short
reset or an interval where a dummy will be inserted if necessary. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit.Job
open Opt
noncomputable section

def FrontPad (d : Job) := d.op.code = 4 ∨ d.op.code = 121 ∨ d.op.code = 144

instance (d : Job) : Decidable d.FrontPad := by unfold FrontPad; infer_instance

structure FrontFacts (d : Job) : Prop where
  width : d.op.width = 2
  slots : d.op.rule.deleted = []
  zero : d.op.rule.anchor = 0
  single : d.op.rule.direct = false
  two : d.op.rule.gross = 2
  bulk : entry d.stock d.base ∈ [3,13]
  reset : d.op.rule.padLong = true ∨ short (entry d.stock (d.base+1))

variable {d : Job} {r : ℕ}

theorem Known.front_atoms (h : d.Known r) (c : d.FrontPad) :
    d.op.width = 2 ∧ entry d.stock d.base ∈ [3,13] ∧
      (d.op.rule.padLong = true ∨ short (entry d.stock (d.base+1))) := by
  rcases c with e|f
  · have v := h.special_rule e (by decide)
    change scan false [three,short] d.atoms at v
    have w : d.op.width = 2 := h.size.symm.trans (scan_exact v).symm
    obtain ⟨x,xs,y,p,v⟩ := scan_cons v
    obtain ⟨u,_,z,q,_⟩ := scan_cons v
    refine ⟨w,?_,Or.inr ?_⟩
    · have g := d.atom_eq (show 0 < d.op.width by omega)
      rw [y,Nat.add_zero] at g
      rw [← g]
      exact List.contains_iff_mem.mp p
    rw [← d.atom_eq (by omega),y,z]
    exact q
  have l : 8 < d.op.code := by omega
  have f0 : entry (masks d.op.code) 0 = 8200 ∧ (masks d.op.code).length = 2 := by
    rcases f with e|e <;> rw [e] <;> decide +kernel
  have w : d.op.width = 2 := (h.mask_size l).symm.trans f0.2
  have b := h.hit l (show 0 < d.op.width by omega)
  rw [f0.1,Nat.add_zero] at b
  have m : ∀ j : Fin 19, Hit 8200 j.val → j.val ∈ [3,13] := by unfold Hit; decide
  refine ⟨w,m ⟨_,Nat.lt_succ_of_le (row_small d.w d.o d.rev d.base)⟩ b,?_⟩
  rcases f with e|e
  · left
    rw [Action.rule,e]; rfl
  right
  have b := h.hit l (show 1 < d.op.width by omega)
  rw [e,show entry (masks 144) 1 = 2 by decide +kernel] at b
  have n : ∀ j : Fin 19, Hit 2 j.val → short j.val = true := by unfold Hit; decide
  exact n ⟨_,Nat.lt_succ_of_le (row_small d.w d.o d.rev _)⟩ b

theorem Known.front_facts (h : d.Known r) (c : d.FrontPad) : d.FrontFacts := by
  obtain ⟨w,v,f⟩ := h.front_atoms c
  have t : d.op.rule.deleted = [] ∧ d.op.rule.anchor = 0 ∧
      d.op.rule.direct = false ∧ d.op.rule.gross = 2 := by
    unfold Action.rule
    rcases c with e|e|e <;> rw [e] <;> exact ⟨rfl,rfl,rfl,rfl⟩
  exact ⟨w,t.1,t.2.1,t.2.2.1,t.2.2.2,v,f⟩

end
end CubicHP.Ratio.Frontier.Interval.Edit.Job
