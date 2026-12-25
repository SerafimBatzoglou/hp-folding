module

public import HP3D.SideRealized

/-! Assign at most three units of a consumed request to its actual pair. Only an unexchanged long end can need more. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Side
open Way Bond Revision Extension

open Assembly Relay Trade EvenRun Tier
open Run Terminal

structure Request (z : Scene) (x : ℝ) : Prop where
  due : blocked z
  live : ¬canceled z
  intact : ¬payable z
  draw : ¬Transfer.event z
  tests : slots z
  previous : erased (p z) → slots (p z)
  safe : secure z
  cap : x ≤ 6
  single : S z → x ≤ 2
  exchanged : Exchange.event z → x ≤ 2
  share : blocked (next z) → x ≤ 3
  consumed : erased (p z) → D (next z) → x ≤ 3

def Admissible (f : Field) := Fixed f ∧ (∀ z, 0 ≤ f z) ∧
  ∀ᶠ z in bulk, 0 < f z → Request z (f z)

def requested (f : Field) (z : Scene) := 0 < f z ∨ 0 < f (next z)
def takeSide (f : Field) (z : Scene) := erased z ∧ requested f z ∧ ¬Bypass.event z
def keepSwap (f : Field) (z : Scene) := Bypass.remaining z ∧ ¬takeSide f z

def carry (f : Field) (z : Scene) : ℝ := if erased z then min 3 (f (next z)) else 0
def adjusted (f : Field) (z : Scene) := f z + carry f z + (-1)*carry f (p z)

variable {f : Field}
theorem compatible (f : Field) : Compatible (keepSwap f) := fun _ v => v.1

theorem carry_bounds (h : Admissible f) (z : Scene) : 0 ≤ carry f z ∧ carry f z ≤ 3 := by
  unfold carry
  split
  · exact ⟨le_min (by norm_num) (h.2.1 _),min_le_left ..⟩
  norm_num

theorem carry_fixed (h : Admissible f) : Fixed (carry f) :=
  ⟨3,by norm_num,fun z => by
    rw [abs_of_nonneg (carry_bounds h z).1]
    exact (carry_bounds h z).2⟩

theorem adjusted_fixed (h : Admissible f) : Fixed (adjusted f) :=
  (h.1.add (carry_fixed h)).add ((before.fixed (carry_fixed h)).scale (-1))

theorem adjusted_mean (L : Limit) (h : Admissible f) : mean L (adjusted f) = mean L f := by
  have d := carry_fixed h
  unfold adjusted p
  rw [add L (h.1.add d) ((before.fixed d).scale (-1)),add L h.1 d,scale L (before.fixed d),
    before.preserve L d (fun z => (carry_bounds h z).1)]
  ring

theorem bypass_flags : ∀ᶠ z in bulk, Bypass.event z →
    (S z ∨ Exchange.event z) ∧ ¬blocked (next z) := by
  filter_upwards [Bypass.decode,late_iff,mid_iff,Exchange.flags,ahead.via blocked_iff,long_partner]
    with z a b c d e t
  rintro ⟨k,u,m⟩
  have y := a k u m
  cases g : k.2
  · exact ⟨.inl (y.short g),fun w => t (e.mp w).1 (y.short g)⟩
  have l := b.mpr (Transfer.prefix_pair y.bound y.start)
  have r : Exchange.event z := ⟨⟨y.single,fun p =>
      (Bypass.first_empty y (Run.reserve p)).elim⟩,
    .inl ⟨c.mpr ⟨l,(y.longer g).1⟩,(y.longer g).2⟩⟩
  exact ⟨.inr r,(d r).2.2.2.1⟩


end Side
end Scene
end
end HP3D.Profile
