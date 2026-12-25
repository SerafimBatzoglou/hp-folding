module

public import CubicHP.RunLines
public import CubicHP.SegmentProof

/-! No price graph or switch witness is required of the physical solver. -/
@[expose] public section
namespace CubicHP.Ratio
namespace Frontier.Run
open Bands

theorem price_graph {w : Word} {r : Rows} (e : Expands (lines w) r) :
    Graph ((LocalPlan.plans w).price w) r := graph (readings w) e

structure RowsPaid (w : Word) (c : ℕ) (a : Tilings) : Prop where
  expand : Expands (lines w) (rows a)
  cuts : ∀ t u, ∃ s : Slide.Roll, s.Correct (minority w) (rows a false t) (rows a true u) ∧
    ∀ j < s.size, s.Paid j c

def SolverSpec : Prop :=
  ∃ c : Solver, Cost.Program c ∧ ∀ w, cutoff ≤ minority w →
    ∃ a, RowsPaid w (c w).score a

theorem SolverSpec.build (h : SolverSpec) : Frontier.Construction := by
  obtain ⟨c,p,f⟩ := h
  refine ⟨c,p,fun w l => ?_⟩
  obtain ⟨a,t⟩ := f w l
  exact ⟨a,⟨lines w,readings w,t.expand⟩,t.cuts⟩

end Frontier.Run

theorem runs_suffice (h : Frontier.Run.SolverSpec) : Target := segments_suffice h.build

end CubicHP.Ratio
