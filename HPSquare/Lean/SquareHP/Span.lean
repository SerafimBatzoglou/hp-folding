module

public import SquareHP.Strands

/-! All ten B visits require at least nineteen consecutive degree-two
    sites in the path, since consecutive letters have opposite parity. -/
@[expose] public section
namespace SquareHP.Rails.Size.Program

def opposite (a b : Fin 21) : Prop := (a.val < 11 ↔ 11 ≤ b.val)

theorem minority_length (l : List (Fin 21)) (h : l.IsChain opposite) :
    2*(l.filter (fun a => decide (11 ≤ a.val))).length ≤ l.length + 1 := by
  induction l using List.twoStepInduction with
  | nil => simp
  | singleton a =>
    by_cases ha : 11 ≤ a.val <;> simp [ha]
  | cons_cons a b l ih _ =>
    have e := List.isChain_cons_cons.mp h
    have q := e.1
    unfold opposite at q
    have t := ih (List.isChain_cons.mp e.2).2
    by_cases ha : 11 ≤ a.val
    · have hb : ¬11 ≤ b.val := by omega
      simp [ha,hb]
      omega
    · have hb : 11 ≤ b.val := by omega
      simp [ha,hb]
      omega

variable {s : Size} (B : s.Program) (f : Fold B.schedule.tape.word)

theorem opposite_adj (i j : HPos B.schedule.tape.word) (h : f.graph.Adj i j) :
    opposite (B.arm i) (B.arm j) := by
  obtain ⟨p,rfl⟩ := (Mark.site_bijective B.schedule.tape).2 i
  obtain ⟨q,rfl⟩ := (Mark.site_bijective B.schedule.tape).2 j
  rw [opposite,arm,arm,B.arm_site,B.arm_site]
  exact Mark.across _ f h

namespace Strand
variable {B f} {c : f.graph.ConnectedComponent} (C : B.Strand f c)

theorem alternating : (C.walk.support.map B.arm).IsChain opposite :=
  List.isChain_map_of_isChain _ (B.opposite_adj f) C.walk.isChain_adj_support

theorem lower : 18 ≤ C.walk.length := by
  let L := C.walk.support.map B.arm
  let Q := L.filter (fun a => decide (11 ≤ a.val))
  have sub : bArms ⊆ Q.toFinset := by
    intro a ha
    exact List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨C.covers a ha,decide_eq_true (Finset.mem_filter.mp ha).2⟩)
  have h : 10 ≤ Q.length := ten ▸ (Finset.card_le_card sub).trans (List.toFinset_card_le Q)
  have e : 2*Q.length ≤ L.length + 1 := minority_length _ C.alternating
  unfold L at e
  rw [List.length_map,SimpleGraph.Walk.length_support] at e
  omega

end Strand
end SquareHP.Rails.Size.Program
