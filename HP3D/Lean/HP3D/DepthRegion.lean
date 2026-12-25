module

public import HP3D.DepthRow

/-! The assembly fits in one plane. The two rays beyond the outer endpoints remain free even if the interior connectors are unbounded. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


def region (x z : ℤ) (n : ℕ) (p q : ℤ) : Set Cell := {v |
  v 2=z ∧ x ≤ v 0 ∧ v 0 < x+n ∧ 0 ≤ v 1 ∧ (v 0=x → v 1 ≤ p) ∧ (v 0=x+n-1 → v 1 ≤ q)}

variable {k : ℕ} {x z p q u v : ℤ} {n m : ℕ}

theorem Block.locate (b : Block k) (x z : ℤ) :
    b.area x z ⊆ region x z b.n b.first b.last := by
  rintro y ⟨d,i,a,c,l,r⟩
  refine ⟨d,by omega,by omega,by omega,?_,?_⟩
  · intro e
    have : i=0 := by omega
    rw [this] at r
    unfold first
    omega
  intro e
  have : i=b.n-1 := by omega
  rw [this] at r
  unfold last
  omega

open Returns.Face

theorem near_left {y : Cell} (l : y ∈ region x z n p q)
    (d : y ∈ roof (x+n-1) (x+n) q u z) : y=pt (x+n-1) q z := by
  rcases d with ⟨g,e,_⟩|⟨g,_,_⟩
  · exact extCell g (le_antisymm (l.2.2.2.2.2 g) e) l.1
  have := l.2.2.1
  omega

theorem near_right {y : Cell}
    (d : y ∈ region x z n p q ∪ roof (x+n-1) (x+n) q u z)
    (l : y ∈ region (x+n) z m u v) : y=pt (x+n) u z := by
  have := l.2.1
  rcases d with d|⟨g,_,_⟩|⟨g,e,_⟩
  · have := d.2.2.1; omega
  · omega
  exact extCell g (le_antisymm (l.2.2.2.2.1 g) e) l.1

theorem merge_region (a : 2 ≤ n) (b : 2 ≤ m) (i : 0 ≤ q) (j : 0 ≤ u) :
    (region x z n p q ∪ roof (x+n-1) (x+n) q u z) ∪ region (x+n) z m u v ⊆
      region x z (n+m) p v := by
  intro y d
  simp only [region,roof,top,Set.mem_union,Set.mem_ofPred_eq,Nat.cast_add] at d ⊢
  omega

end HP3D.Profile.Runs.Depth
