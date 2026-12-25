module

public import HP3D.SixPad

/-! The exterior turn between any two neighboring pads. The length bound is in physical steps, with no parity restriction. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts
noncomputable section
namespace Pads

namespace Tip
variable {p q : Tip} {n : ℕ}

def Close (p q : Tip) :=
  (p.edge=q.edge ∧ (p.z+1=q.z ∨ q.z+1=p.z)) ∨
  (p.z=q.z ∧ (p.edge+1=q.edge ∨ q.edge+1=p.edge))

theorem rails (e : Close p q) :
    Both p.finish q.finish (Face.top p.edge 2 p.z ∪ Face.top q.edge 2 q.z) := by
  unfold finish
  rcases e with ⟨a,b|b⟩|⟨a,b|b⟩
  · rw [← a,← b]; exact Face.along_rails ..
  · rw [a,← b,Set.union_comm]
    exact ⟨(Face.along_rails ..).2,(Face.along_rails ..).1⟩
  · rw [← a,← b]; exact Face.across_rails ..
  rw [a,← b,Set.union_comm]
  exact ⟨(Face.across_rails ..).2,(Face.across_rails ..).1⟩

theorem turn (e : Close p q) (d : Disjoint p.space q.space) (g : p.cost+q.cost < n) :
    Wire (p.space ∪ q.space) p.start q.start n 9 := by
  have dis := Set.disjoint_left.mp d
  have y := Face.wiring (rails e).1 (show 0 < n-p.cost-q.cost by omega)
  have a := p.walk.append y (by
    rintro u h (b|b)
    · exact joint h b
    exact (dis (p.subset h) (q.top b)).elim)
  have r := a.append (Face.flip q.walk) (by
    rintro u (h|h|h) b
    · exact (dis (p.subset h) (q.subset b)).elim
    · exact (dis (p.top h) (q.subset b)).elim
    exact joint b h)
  rw [show p.cost+(n-p.cost-q.cost)+q.cost=n by omega] at r
  apply r.mono _ (by decide)
  rintro u ((h|h|h)|h)
  · exact .inl (p.subset h)
  · exact .inl (p.top h)
  · exact .inr (q.top h)
  exact .inr (q.subset h)

theorem bridge {w : Gaps} (e : Close p q) (d : Disjoint p.space q.space)
    (g : p.cost+q.cost < Lower.span w) (D : Finset Site) :
    Built w (p.space ∪ q.space) p.start q.start 9 ∅ D 0 :=
  keep ((endpoints w (turn e d g)).mono (Set.Subset.refl _) le_rfl (empty_subset _)) D

end Tip

end Pads
end

end Tiles

end HP3D.Profile.Runs
