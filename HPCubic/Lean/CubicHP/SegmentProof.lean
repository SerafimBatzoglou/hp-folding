module

public import CubicHP.SwitchRuns
public import CubicHP.Frontiers.Proof01

/-! All six concrete graph bounds and the reduction from the physical
rows and cuts to the exact 199/500 approximation theorem. -/
@[expose] public section
namespace CubicHP.Ratio
namespace Frontier
open Packed.Data Bands

theorem six : Six := by
  intro b h d zs
  cases b <;> cases h
  · exact bound00 d zs
  · exact bound01 d zs
  · exact bound10 d zs
  · exact bound11 d zs
  · exact bound20 d zs
  · exact bound21 d zs

theorem graph {w : Word} {f : Lines} {r : Rows} (s : Readings w f) (e : Expands f r) :
    Graph ((LocalPlan.plans w).price w) r := by
  obtain ⟨_,h⟩ := s.sections.division.support e
  exact h.graph six

structure Physical (w : Word) (c : ℕ) (a : Tilings) : Prop where
  lines : ∃ f, Readings w f ∧ Expands f (rows a)
  pair : ∀ t u, ∃ s : Slide.Roll, s.Correct (minority w) (rows a false t) (rows a true u) ∧
    ∀ j < s.size, s.Paid j c

def Construction : Prop :=
  ∃ c : Solver, Cost.Program c ∧ ∀ w, cutoff ≤ minority w →
    ∃ a, Physical w (c w).score a

theorem Construction.program (p : Construction) : Slide.Program := by
  obtain ⟨c,time,g⟩ := p
  refine ⟨c,time,fun w h => ?_⟩
  obtain ⟨a,r⟩ := g w h
  obtain ⟨f,s,e⟩ := r.lines
  exact ⟨a,graph s e,r.pair⟩

end Frontier

theorem segments_suffice (p : Frontier.Construction) : Target := cuts_suffice p.program

end CubicHP.Ratio
