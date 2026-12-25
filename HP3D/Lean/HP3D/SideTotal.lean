module

public import HP3D.SideHit

/-! The sum of the 66 offers is admissible. Only one summand can be positive, without making any choice of ordering. -/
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

namespace Table

def total (z : Scene) := ∑ r ∈ rules.toFinset, (r.points : ℝ)*flag r.hit z

theorem sum_mean (s : Finset Rule) (L : Limit) :
    Fixed (fun z => ∑ r ∈ s, (r.points : ℝ)*flag r.hit z) ∧
    mean L (fun z => ∑ r ∈ s, (r.points : ℝ)*flag r.hit z) =
      ∑ r ∈ s, (r.points : ℝ)*prob L r.hit := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty,Fixed.const,const,and_self]
  | @insert r s n ih =>
    have d := (Fixed.flag r.hit).scale (r.points:ℝ)
    simp only [sum_insert n]
    refine ⟨d.add ih.1,?_⟩
    rw [add L d ih.1,scale L (Fixed.flag r.hit),ih.2]
    rfl

theorem admissible (L : Limit) : Admissible total := by
  refine ⟨(sum_mean _ L).1,fun z => sum_nonneg (fun i _ =>
    mul_nonneg (Nat.cast_nonneg _) (flag_ge ..)),?_⟩
  filter_upwards [request] with z d v
  obtain ⟨r,e,p⟩ : ∃ r ∈ rules.toFinset, Rule.hit r z := by
    by_contra! u
    have g : total z = 0 := sum_eq_zero fun i m => by rw [flag_off (u i m),mul_zero]
    exact (ne_of_gt v) g
  have h : total z = r.points := by
    rw [total,sum_eq_single_of_mem r e,flag_on p,mul_one]
    intro j t n
    rw [flag_off (show ¬Rule.hit j z from fun k => n
      (exclusive (List.mem_toFinset.mp t) (List.mem_toFinset.mp e) k p)),mul_zero]
  rw [h]
  exact d _ (List.mem_toFinset.mp e) p

end Table

end Side
end Scene
end
end HP3D.Profile
