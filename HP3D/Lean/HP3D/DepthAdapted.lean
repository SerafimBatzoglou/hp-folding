module

public import HP3D.DepthAdapter

/-! Fit an entire extended row inside its plane, including a fixed number of original gaps at each end. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


open Returns.Face

variable {k : ℕ}

def enlarged (r : Row k) (x z : ℤ) :=
  (adapter (x-1) x r.first z ∪ region x z r.len r.first r.final) ∪
    adapter (x+r.len) (x+r.len-1) r.final z

theorem extended (r : Row k) (x z : ℤ) (d : k ≤ 20) {a b : Gaps}
    (l : 20 ≤ a.length) (u : 20 ≤ b.length) :
    Built (a++r.word++b) (enlarged r x z) (pt (x-1) 1 z) (pt (x+r.len) 1 z)
      (6+r.turns+6) (r.sites x z) (r.sites x z) r.paid := by
  have p := (adapt_start r x z d l).join (r.assemble x z) (by
    rintro y (e|e) g
    · have := e.1
      have := g.2.1
      omega
    exact extCell e.1 (le_antisymm (g.2.2.2.2.1 e.1) e.2.1) g.1)
  have w := p.join (adapt_end r x z d u) (by
    rintro y (e|e) f
    · have := r.wide
      have h : y 0 ≤ x := by
        rcases e with l|l <;> have := l.1 <;> omega
      rcases f with g|g <;> have := g.1 <;> omega
    rcases f with g|g
    · have := e.2.2.1
      have := g.1
      omega
    exact extCell g.1 (le_antisymm (e.2.2.2.2.2 g.1) g.2.1) e.1)
  rwa [empty_union,union_empty,zero_add,add_zero] at w

theorem extent {r : Row k} {v : Cell} {x z : ℤ} (g : v ∈ enlarged r x z) :
    v 2=z ∧ x-1 ≤ v 0 ∧ v 0 ≤ x+r.len ∧ 0 ≤ v 1 := by
  have := r.wide
  have := r.ends
  simp only [enlarged,adapter,roof,top,region,Set.mem_union,Set.mem_ofPred_eq] at g
  omega

end HP3D.Profile.Runs.Depth
