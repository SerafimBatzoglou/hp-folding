module

public import HP3D.StripFlexDirectory

/-! Expand any number of positive arcs. Only true flags in the expanded sections can reduce the net payment. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Flex
open Train Burst

/-- A zero flag stays a singleton. Each positive flag can stand for any
nonempty block other than a singleton zero. -/
inductive Stretch : Flags → Flags → Prop
  | nil : Stretch [] []
  | zero {u v : Flags} (a : Stretch u v) : Stretch (false::u) (false::v)
  | pos {u v w : Flags} (l : w≠[]) (p : w≠[false]) (a : Stretch u v) :
      Stretch (true::u) (w++v)

variable {c f : Flags} {d : ℕ}

theorem limits (d : ℕ) (w : Flags) (l : w≠[]) (p : w≠[false]) :
    w.length ≤ bid d w + w.count true ∧ bid d w ≤ 4*w.length := by
  match w with
  | [] => contradiction
  | [false] => contradiction
  | [true] => simp [bid,premium,plainCost]
  | [x,y] =>
    have := pairs d x y
    have a : plainCost [x,y] ≤ bid d [x,y] := le_max_left _ _
    rw [plainCost,ite_eq_left (by simp)] at a
    simp only [List.length_cons,List.length_nil] at a ⊢
    omega
  | x::y::z::u =>
    simp only [bid,premium,plainCost,List.length_cons]
    split <;> omega

theorem Stretch.quote (a : Stretch c f) (h : Six.allows d c) :
    ∃ v, Quote c.length d f v ∧
      f.length+c.count true ≤ c.length+f.count true+v ∧ v ≤ 4*f.length := by
  induction a generalizing d with
  | nil => exact ⟨0,.nil,by simp,by simp⟩
  | zero _ ih =>
    obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨v,u,r,s⟩ := ih q
    refine ⟨_,Quote.cons (a:=[false]) (by simp) p u,?_⟩
    simp only [List.length_cons,List.count_cons,bid,plainCost,premium] at *
    simp
    omega
  | @pos c f w l p _ ih =>
    obtain ⟨g,q⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨v,u,r,s⟩ := ih q
    have a : permits (d%4096) w := by simpa [permits,p] using g
    have := limits (d%4096) w l p
    refine ⟨_,Quote.cons l a u,?_⟩
    simp only [List.length_cons,List.length_append,List.count_cons_self,List.count_append]
    omega

end Flex

end Detour.Library
end HP3D.Profile.Runs.Strip
