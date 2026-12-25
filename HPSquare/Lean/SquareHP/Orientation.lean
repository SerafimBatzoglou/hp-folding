module

public import SquareHP.Segment

/-! Four consecutive full sites force the same direction of comparison
    between visits two steps apart. One reversal suffices for the run. -/
@[expose] public section
namespace SquareHP.Rails.Size.Program
variable {s : Size} {B : s.Program} {f : Fold B.schedule.tape.word}
  {c : f.graph.ConnectedComponent} {v : ℕ → HPos B.schedule.tape.word}

namespace Segment
variable (h : Segment f B.arm c v)
include h

theorem arm_ne {t u : ℕ} (ht : t ≤ 18) (hu : u ≤ 18) (ne : t ≠ u) :
    B.arm (v t) ≠ B.arm (v u) := fun e => ne (h.inj t u ht hu e)

theorem row_ne {t u : ℕ} (ht : t ≤ 18) (hu : u ≤ 18) (ne : t ≠ u) :
    B.lineNo (v t) ≠ B.lineNo (v u) :=
  fun eq => h.arm_ne ht hu ne (Fin.ext (row_inj (B.arm (v t)).isLt (B.arm (v u)).isLt eq))

theorem color (t : ℕ) (ht : t ≤ 18) :
    (11 ≤ (B.arm (v t)).val ↔ t % 2 = 0) := by
  induction t with
  | zero => exact iff_of_true h.starts rfl
  | succ t ih =>
    have := ih (by omega)
    have e := B.opposite_adj f _ _ (h.step t ht)
    unfold opposite at e
    omega

theorem flip (t : ℕ) (ht : t+2 ≤ 18) :
    (!f.page (v t).val (v (t+1)).val) = f.page (v (t+1)).val (v (t+2)).val := by
  have ne : v t ≠ v (t+2) :=
    fun e => h.arm_ne (by omega) ht (by omega : t ≠ t+2) (congrArg B.arm e)
  exact f.switch B.schedule.tape.split B.schedule.tape.capped B.schedule.tape.privateP
    B.tailed (h.step t (by omega)) (h.step (t+1) ht) ne (h.full _ (by omega)) (h.full _ ht)

theorem four (t : ℕ) (ht : t+3 ≤ 18) :
    B.lineNo (v t) < B.lineNo (v (t+2)) ↔ B.lineNo (v (t+1)) < B.lineNo (v (t+3)) := by
  have p := h.flip t (by omega)
  have q := h.flip (t+1) ht
  apply B.page_rows f (h.step t (by omega)) (h.step (t+2) ht)
  · rw [← q,← p,Bool.not_not]
  · have := h.color t (by omega)
    have := h.color (t+2) (by omega)
    omega
  · exact h.arm_ne (by omega) (by omega) (by omega)
  · exact h.arm_ne (by omega) (by omega) (by omega)

theorem direction (t : ℕ) (ht : t+2 ≤ 18) :
    B.lineNo (v 0) < B.lineNo (v 2) ↔ B.lineNo (v t) < B.lineNo (v (t+2)) := by
  induction t with
  | zero => rfl
  | succ t ih => exact (ih (by omega)).trans (h.four t ht)

theorem reverse : Segment f B.arm c (fun t => v (18-t)) := by
  refine ⟨fun t _ => h.full _ (by omega),fun t _ => h.comp _ (by omega),?_,?_,
    (h.color 18 le_rfl).mpr rfl⟩
  · intro t ht
    have a := (h.step (18-(t+1)) (by omega)).symm
    rw [show 18-(t+1)+1 = 18-t by omega] at a
    exact a
  · intro t u ht hu eq
    have := h.inj _ _ (by omega : 18-t ≤ 18) (by omega : 18-u ≤ 18) eq
    omega

theorem orient : ∃ z, Segment f B.arm c z ∧ B.lineNo (z 0) < B.lineNo (z 2) := by
  by_cases e : B.lineNo (v 0) < B.lineNo (v 2)
  · exact ⟨v,h,e⟩
  · have a := mt (h.direction 16 le_rfl).mpr e
    have b := h.row_ne (by decide : 16 ≤ 18) le_rfl (by decide)
    exact ⟨_,h.reverse,lt_of_le_of_ne (le_of_not_gt a) b.symm⟩

end Segment
end SquareHP.Rails.Size.Program
