module
public import TriAPX.HubTails

/-! Instantiate both turned sectors with the complete slot drawings.
Their spellings retain the labels and the times of every paired strip. -/
@[expose] public section
namespace TriAPX
open Finset

namespace Slots
variable {k : ℕ} {T : ℤ}

def hub (k : ℕ) (T : ℤ) (p : 0 < T) : Hub where
  K := 100*spanBudget k T
  e := 25*spanBudget k T
  pos := by
    unfold spanBudget
    have := mul_nonneg p.le (show 0 ≤ (k : ℤ) by omega)
    nlinarith
  gap := by
    unfold spanBudget
    have := mul_nonneg p.le (show 0 ≤ (k : ℤ) by omega)
    nlinarith

namespace Outer
variable (A : Outer k T) (flush : A.S.a = 0)

def wing : (hub k T A.rack.pos).Wing where
  path := A.framePath
  left := by rw [A.frame_ends.1,A.scale]; rfl
  right := by rw [A.frame_ends.2,A.scale]; rfl
  sites z m := by
    obtain ⟨x,y,h⟩ := A.sector flush m
    rw [A.scale] at x y h
    exact ⟨x,y,h.mp⟩

def frameText := A.text (l := A.S.K) (r := A.S.K+25*spanBudget k T)
  A.S.down.le (by have := A.S.down; have := A.budget_pos; omega)

def frame_traces : A.frameText.Traces A.framePath univ := A.traces _ _

theorem paired_frame : A.frameText.Paired := fun _ => rfl

def first_traces : A.frameText.Traces (A.wing flush).first univ :=
  A.frame_traces.placed Turn.rot Turn.unique Turn.unit

def second_traces : A.frameText.Traces (A.wing flush).second univ :=
  A.frame_traces.placed Turn.twice Turn.unique₂ Turn.unit₂

end Outer
end Slots

namespace DiskLabels.Layout.Drawing
variable {D : DiskLabels} {C : Catalog D} {α : Type} [Fintype α] {L : Layout C α}
  {H : Hub} (A : L.Drawing) (h : H.Open A.path)

theorem attained [DecidableEq α] :
    ceiling L.host.word ≤ (h.fold L.host).score + releaseRate D.bound*A.released.card :=
  A.loss (h.agrees _ A.outer.length)

theorem full [DecidableEq α] (ok : A.released = ∅) :
    (h.fold L.host).score = ceiling L.host.word ∧ optimum L.host.word = ceiling L.host.word :=
  A.optimal (h.agrees _ A.outer.length) ok

end DiskLabels.Layout.Drawing
end TriAPX
