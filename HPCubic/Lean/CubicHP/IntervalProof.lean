module

public import CubicHP.IntervalRules
public import CubicHP.RunProof

/-! Physical certificate interface. From here on it suffices to
optimize actual intervals, with no compressed rules to discharge. -/
@[expose] public section
namespace CubicHP.Ratio
namespace Frontier.Interval
open Bands

def Supplies (w : Word) (r : Rows) :=
  ∀ l h i j n, Can l h (row w i j) n → n ≤ (r i (l,h,j)).price

theorem Supplies.expands {w : Word} {r : Rows} (p : Supplies w r) : Expands (Run.lines w) r :=
  fun l h i j n e => p l h i j n (expansion e)

theorem Supplies.graph {w : Word} {r : Rows} (p : Supplies w r) :
    Graph ((LocalPlan.plans w).price w) r := Run.price_graph p.expands

structure Selected (w : Word) (c : ℕ) (a : Tilings) : Prop where
  covers : Supplies w (rows a)
  cuts : ∀ t u, ∃ s : Slide.Roll, s.Correct (minority w) (rows a false t) (rows a true u) ∧
    ∀ j < s.size, s.Paid j c

def Construction : Prop :=
  ∃ c : Solver, Cost.Program c ∧ ∀ w, cutoff ≤ minority w →
    ∃ a, Selected w (c w).score a

theorem Construction.build (h : Construction) : Run.SolverSpec := by
  obtain ⟨c,p,g⟩ := h
  refine ⟨c,p,fun w l => ?_⟩
  obtain ⟨a,r⟩ := g w l
  exact ⟨a,r.covers.expands,r.cuts⟩

end Frontier.Interval

theorem intervals_suffice (h : Frontier.Interval.Construction) : Target := runs_suffice h.build

end CubicHP.Ratio
