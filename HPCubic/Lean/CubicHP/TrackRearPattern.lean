module

public import CubicHP.TrackInner

/-! The four remaining padding patterns share a long first gap,
an internal H in the second gap, and a reset in the third. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit.Job
open Opt
noncomputable section

def RearPad (d : Job) := d.op.code = 5 ∨ d.op.code = 6 ∨ d.op.code = 122 ∨ d.op.code = 145

instance (d : Job) : Decidable d.RearPad := by unfold RearPad; infer_instance

structure RearFacts (d : Job) : Prop where
  width : d.op.width = 3
  slots : d.op.rule.deleted = []
  anchor : d.op.rule.anchor = 1
  single : d.op.rule.direct = false
  two : d.op.rule.gross = 2
  long : ¬short (entry d.stock d.base)
  mid : InteriorHit (entry d.stock (d.base+1))
  reset : d.op.rule.padLong = true ∨ short (entry d.stock (d.base+2))

variable {d : Job} {r : ℕ}

theorem Known.rear_atoms (h : d.Known r) (c : d.RearPad) :
    d.op.width = 3 ∧ ¬short (entry d.stock d.base) ∧ InteriorHit (entry d.stock (d.base+1)) ∧
      (d.op.rule.padLong = true ∨ short (entry d.stock (d.base+2))) := by
  rcases c with e|e|f
  · have v := h.special_rule e (by decide)
    change scan false [(· == 10),(· == 2),anyLetter] d.atoms at v
    have w : d.op.width = 3 := h.size.symm.trans (scan_exact v).symm
    obtain ⟨x,xs,y,p,v⟩ := scan_cons v
    obtain ⟨u,_,z,q,_⟩ := scan_cons v
    have a := d.atom_eq (show 0 < d.op.width by omega)
    have b := d.atom_eq (show 1 < d.op.width by omega)
    rw [y,z,beq_iff_eq.mp p,beq_iff_eq.mp q,Nat.add_zero] at a
    rw [y,z,beq_iff_eq.mp p,beq_iff_eq.mp q] at b
    rw [← a,← b]
    exact ⟨w,by change ¬short 10; decide,by change InteriorHit 2; decide,Or.inl (by rw [Action.rule,e]; rfl)⟩
  · have v := h.special_rule e (by decide)
    change scan false [(· == 10),fun x => [7,17].contains x,(· == 1)] d.atoms at v
    have w : d.op.width = 3 := h.size.symm.trans (scan_exact v).symm
    obtain ⟨x,xs,y,p,v⟩ := scan_cons v
    obtain ⟨u,us,z,q,v⟩ := scan_cons v
    obtain ⟨j,js,k,m,_⟩ := scan_cons v
    have a := d.atom_eq (show 0 < d.op.width by omega)
    rw [Nat.add_zero] at a
    rw [← a,← d.atom_eq (show 1 < d.op.width by omega),
      ← d.atom_eq (show 2 < d.op.width by omega),y,z,k,beq_iff_eq.mp p,beq_iff_eq.mp m]
    refine ⟨w,by change ¬short 10; decide,?_,Or.inr rfl⟩
    change InteriorHit u
    have := List.contains_iff_mem.mp q
    simp only [List.mem_cons,List.not_mem_nil,or_false] at this
    rcases this with rfl|rfl <;> decide
  have l : 8 < d.op.code := by omega
  have f0 : entry (masks d.op.code) 0 = 434684 ∧
      (entry (masks d.op.code) 1 = 4 ∨ entry (masks d.op.code) 1 = 131204) ∧
      (masks d.op.code).length = 3 := by
    rcases f with e|e <;> rw [e] <;> decide +kernel
  have w : d.op.width = 3 := (h.mask_size l).symm.trans f0.2.2
  have a := h.hit l (show 0 < d.op.width by omega)
  have b := h.hit l (show 1 < d.op.width by omega)
  rw [f0.1,Nat.add_zero] at a
  have left : ∀ j : Fin 19, Hit 434684 j.val → ¬short j.val := by unfold Hit; decide
  have mid : ∀ j : Fin 19, Hit 4 j.val ∨ Hit 131204 j.val → InteriorHit j.val := by
    unfold Hit; decide
  refine ⟨w,left ⟨_,Nat.lt_succ_of_le (row_small d.w d.o d.rev d.base)⟩ a,
    mid ⟨_,Nat.lt_succ_of_le (row_small d.w d.o d.rev (d.base+1))⟩ ?_,?_⟩
  · rcases f0.2.1 with g|g
    · exact Or.inl (g ▸ b)
    exact Or.inr (g ▸ b)
  rcases f with e|e
  · left; rw [Action.rule,e]; rfl
  right
  have t := h.hit l (show 2 < d.op.width by omega)
  rw [e,show entry (masks 145) 2 = 2 by decide +kernel] at t
  have n : ∀ j : Fin 19, Hit 2 j.val → short j.val = true := by unfold Hit; decide
  exact n ⟨_,Nat.lt_succ_of_le (row_small d.w d.o d.rev _)⟩ t

theorem Known.rear_facts (h : d.Known r) (c : d.RearPad) : d.RearFacts := by
  obtain ⟨w,l,m,u⟩ := h.rear_atoms c
  have t : d.op.rule.deleted = [] ∧ d.op.rule.anchor = 1 ∧
      d.op.rule.direct = false ∧ d.op.rule.gross = 2 := by
    unfold Action.rule
    rcases c with e|e|e|e <;> rw [e] <;> exact ⟨rfl,rfl,rfl,rfl⟩
  exact ⟨w,t.1,t.2.1,t.2.2.1,t.2.2.2,l,m,u⟩

end
end CubicHP.Ratio.Frontier.Interval.Edit.Job
