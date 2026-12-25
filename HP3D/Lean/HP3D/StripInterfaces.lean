module

public import HP3D.StripSplitMasks

/-! Every original interface can be replaced by two joints at opposite ends of a dense stack. The layers at those ends can be chosen independently. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour

theorem included_self (m : ℕ) : included m m := by simp [included]

theorem included_shift {a b : ℕ} (h : included a b) (s : ℕ) :
    included (a <<< s) (b <<< s) := by
  rw [included,← Nat.shiftLeft_and_distrib,show a &&& b=a from eq_of_beq h,beq_self_eq_true]

namespace Library.Dense

theorem smaller (p : Bool) (i : ℕ) :
    ∃ j ∈ [2,6], included (row false j).E (row p i).E := by
  have h := List.all_eq_true.mp minima (i%47) (List.mem_range.mpr (by omega))
  rw [(facts p i).2.2.2.1]
  have m : dominates i = true := by simpa only [dominates,row,index,Nat.mod_mod] using h
  rcases Bool.or_eq_true_iff.mp m with g|g
  · exact ⟨2,by simp,g⟩
  exact ⟨6,by simp,g⟩

theorem charges {b : Batch} (h : b ∈ allRows) (p : Bool) (i : ℕ) :
    send envelope upper b.panel ≤ b.panel.across (row p i) ∧
    receive upper b.panel ≤ (row p i).across b.panel := by
  obtain ⟨j,t,e⟩ := smaller p i
  have g : splitTest b.panel := List.all_eq_true.mp split_cert _ h
  simp only [splitTest,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at g
  obtain ⟨x,y⟩ := g.2 j t
  constructor
  · exact x.trans (more_contact (included_self _) (included_shift e _))
  apply y.trans
  rw [Panel.across,Panel.across,(facts false j).1,(facts p i).1]
  exact more_contact e (included_self _)

theorem interface {a b : Batch} (l : a ∈ allRows) (r : b ∈ allRows)
    (p q : Bool) (i j : ℕ) :
    a.panel.across b.panel ≤ a.panel.across (row p i) + (row q j).across b.panel := by
  have g : splitTest b.panel := List.all_eq_true.mp split_cert _ r
  have h := (Bool.and_eq_true_iff.mp g).1
  exact (split_contact upper _ _ h).trans (Nat.add_le_add (charges l p i).1 (charges r q j).2)

end Library.Dense
end Detour

end HP3D.Profile.Runs.Strip
