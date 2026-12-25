module

public import CubicHP.Group
public import Mathlib.Data.List.Perm.Basic

/-! Return from tile order to chain order. Equality of some strand
    programs does not require identifying their separate occurrences. -/
@[expose] public section
namespace CubicHP.Build

theorem scatter {α β : Type} (l : List α) (a d s : α → β) (i : β) :
    (l.flatMap fun x => [a x,d x,s x] ++ List.replicate 3 i).Perm
      (l.map a ++ l.map d ++ l.map s ++ List.replicate (3*l.length) i) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [← Multiset.coe_eq_coe] at ih ⊢
    simp only [List.flatMap_cons,List.length_cons,Nat.mul_succ,List.replicate_add,List.map_cons]
    rw [← Multiset.coe_add,ih]
    have head (y : β) (v : List β) : (↑(y::v) : Multiset β) = {y} + ↑v := rfl
    simp only [← Multiset.coe_add,head,Multiset.coe_nil,add_zero]
    ac_rfl

theorem reorder {α : Type} {g : ℕ} (σ : Equiv.Perm (Fin g)) (f : Fin g → α) :
    ((List.finRange g).map (fun i => f (σ i))).Perm (List.ofFn f) := by
  have h : ((List.finRange g).map σ).Perm (List.finRange g) := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange g).map σ.injective)
      (List.nodup_finRange g)).mpr
    intro i
    exact ⟨fun _ => List.mem_finRange i,fun _ =>
      List.mem_map.mpr ⟨σ.symm i,List.mem_finRange _,σ.apply_symm_apply _⟩⟩
  rw [List.ofFn_eq_map]
  simpa only [List.map_map,Function.comp_def] using h.map f

theorem lift_order {α β : Type} {l : List α} {k : List β} {f : α → β} (h : (l.map f).Perm k) :
    ∃ u, l.Perm u ∧ u.map f = k := by
  have eq : k.Perm (l.map f) := h.symm
  have rel := congrFun (congrFun (List.eq_map_comp_perm f) k) l
  obtain ⟨u,m,perm⟩ := Eq.mpr rel eq
  exact ⟨u,perm.symm,m.symm⟩

end CubicHP.Build
