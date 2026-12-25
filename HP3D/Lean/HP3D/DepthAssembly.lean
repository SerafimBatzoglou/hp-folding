module

public import HP3D.DepthRegion

/-! Every sequence of variable-depth blocks and intervening gap words ending positively has a paid physical walk. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


open Returns.Face
variable {k : ℕ}

theorem Block.place (b : Block k) (x z : ℤ) :
    Built (solid b.count) (region x z b.n b.first b.last) (pt x b.first z)
      (pt (x+b.n-1) b.last z) (b.count-1) (b.sites x z) (b.sites x z) 0 :=
  keep ((b.placed x z).mono (b.locate x z) le_rfl (Subset.refl _)) _

namespace Row

theorem ends (s : Row k) :
    1 ≤ s.first ∧ s.first ≤ k ∧ 1 ≤ s.final ∧ s.final ≤ k := by
  induction s with
  | last b =>
    have := b.ok.depth
    have := b.ends
    rw [first,final]
    omega
  | cons b _ _ s ih =>
    have := b.ok.depth
    have := b.ends
    rw [first,final]
    omega

theorem bridge (s : Row k) (b : Block k) (x z : ℤ) {w : Gaps} (a : Ends w) :
    Built w (roof (x+b.n-1) (x+b.n) b.last s.first z)
      (pt (x+b.n-1) b.last z) (pt (x+b.n) s.first z) 6 ∅ {site (pt (x+b.n-1) b.last z)}
      (w.length-positives w) := by
  cases s with
  | last c | cons c _ _ _ =>
    simpa only [first,sub_add_cancel] using b.connect c (x+b.n-1) z a

theorem assemble (s : Row k) (x z : ℤ) :
    Built s.word (region x z s.len s.first s.final) (pt x s.first z)
      (pt (x+s.len-1) s.final z) s.turns (s.sites x z) (s.sites x z) s.paid := by
  induction s generalizing x with
  | last b => exact b.place x z
  | cons b w a s ih =>
    have r := (b.place x z).append (s.bridge b x z a) (fun _ => near_left)
    rw [union_empty,union_eq_left.mpr (singleton_subset_iff.mpr (b.tail x z)),zero_add] at r
    have g := r.append (ih (x+b.n)) (fun _ => near_right)
    have d := b.ends
    have e := s.ends
    have := b.ok.depth
    rw [word,len,first,final,turns,paid,sites,Nat.cast_add,← add_assoc x]
    exact g.mono (merge_region b.lengths.1 s.wide (by omega) (by omega))
      le_rfl (Subset.refl _) (Subset.refl _) le_rfl

end Row

end HP3D.Profile.Runs.Depth
