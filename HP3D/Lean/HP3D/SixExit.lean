module

public import HP3D.SixTurn

/-! Exit two columns beyond either boundary, then move down as far as the remaining letters require. Both faces use decreasing normalized z. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts
noncomputable section
namespace Pads

def below (x z : ℤ) (n : ℕ) : Set Cell :=
  {p | p 0=x ∧ p 1=2 ∧ z-n ≤ p 2 ∧ p 2 ≤ z}

theorem descend (x z : ℤ) (n : ℕ) :
    Wire (below x z n) (pt x 2 z) (pt x 2 (z-n)) n 1 := by
  apply finite (d:=pt 0 0 (-1)) (by unfold Step Adj; decide)
  · apply extCell <;> simp [ray,sub_eq_add_neg]
  intro i hi
  simp [below,ray]
  omega

namespace Tip

def outward (p : Tip) (f : Bool) := if f then p.edge+2 else p.edge-2
def side (p : Tip) (f : Bool) := if f then p.x < p.edge else p.edge < p.x
def exitSet (p : Tip) (f : Bool) (n : ℕ) :=
  p.space ∪ segmentX p.edge (p.outward f) 2 p.z ∪ below (p.outward f) p.z n

variable {p : Tip} {f : Bool}

theorem leave (h : p.side f) (n : ℕ) :
    Wire (p.exitSet f n) p.start (pt (p.outward f) 2 (p.z-n)) (p.cost+2+n) 4 := by
  have a := horizontal p.edge (p.outward f) 2 p.z
  have e : lengthX p.edge (p.outward f)=2 := by unfold lengthX outward; split <;> omega
  rw [e] at a
  have d := p.walk.append a (by
    intro u b c
    have w := bounds (p.subset b)
    suffices g : u 0=p.edge from extCell g c.2.2.1 c.2.2.2
    simp only [segmentX,outward,Set.mem_ofPred_eq] at c
    unfold side at h
    split_ifs at * <;> omega)
  have r := d.append (descend _ _ n) (by
    rintro u (b|b) c
    · have w := bounds (p.subset b)
      have t := c.1
      unfold side at h
      unfold outward at t
      split_ifs at * <;> omega
    exact extCell c.1 c.2.1 b.2.2.2)
  exact r.mono (Set.union_subset_union (Set.union_subset_union p.subset (Set.Subset.refl _))
    (Set.Subset.refl _)) le_rfl

end Tip

end Pads
end

end Tiles

end HP3D.Profile.Runs
