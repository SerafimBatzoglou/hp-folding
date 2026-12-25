module

public import CubicHP.SwitchEnds

/-! Two cut positions in the original linear order give three
consecutive intervals. A cut at a switch can be assigned to the
first side, since the terminal switch in that prefix costs zero. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier
noncomputable section
open Finset Circle

def zone (w : Word) (k : ℕ) :=
  (if k < pivot w then 0 else 1) + (if k < rank w (left w) then 0 else 1)

def group (w : Word) (r : ℕ) := (interior w).filter fun k => zone w k = r
def due (w : Word) (r : ℕ) := ∑ k ∈ group w r, fee w k

variable {w : Word} {i j k r : ℕ}

theorem zone_le (w : Word) (k : ℕ) : zone w k ≤ 2 := by
  unfold zone
  split_ifs <;> decide

theorem zone_mono (w : Word) (h : i ≤ j) : zone w i ≤ zone w j := by
  unfold zone
  split_ifs <;> omega

theorem zone_eq (h : zone w i = zone w j) :
    (pivot w ≤ i ↔ pivot w ≤ j) ∧
    (rank w (left w) ≤ i ↔ rank w (left w) ≤ j) := by
  unfold zone at h
  split_ifs at h <;> omega

theorem same_side (a : i ∈ group w r) (b : j ∈ group w r) :
    (origin w i < left w ↔ origin w j < left w) ∧
    origin w i + j = origin w j + i := by
  obtain ⟨x,y⟩ := zone_eq ((mem_filter.mp a).2.trans (mem_filter.mp b).2.symm)
  have u := mem_range.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp a).1).1).1
  have v := mem_range.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp b).1).1).1
  have := pivot_le w
  have := split w
  unfold origin
  unfold rank at y
  split_ifs at * <;> omega

theorem consecutive (a : i ∈ group w r) (b : j ∈ group w r)
    (c : k ∈ linear w) (x : i < k) (y : k < j) : k ∈ group w r := by
  obtain ⟨m,p⟩ := mem_filter.mp a
  obtain ⟨n,q⟩ := mem_filter.mp b
  have := zone_mono w x.le
  have := zone_mono w y.le
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨c,⟨i,(mem_filter.mp m).1,x⟩,j,(mem_filter.mp n).1,y⟩,
    by omega⟩

theorem zone_sum (w : Word) : inside w = due w 0 + due w 1 + due w 2 := by
  unfold inside due group
  rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  have := zone_le w k
  split_ifs <;> omega

/-- The remaining interface to the streams has only three blocks.
The same lines are used for each price table on a fixed reading. -/
structure Sections (w : Word) (f : Lines) : Prop where
  blocks : ∃ s : ℕ → Segment, (∀ r ≤ 2, due w r ≤ (s r).price) ∧
    ∀ i j, Placed i j [s 0,s 1,s 2] (f i j)

theorem Sections.division {f : Lines} (a : Sections w f) :
    Division ((LocalPlan.plans w).price w) f := by
  obtain ⟨s,b,c⟩ := a.blocks
  refine ⟨[s 0,s 1,s 2],le_rfl,?_,c⟩
  have h := retained_bound w
  rw [zone_sum] at h
  have := b 0 (by decide)
  have := b 1 (by decide)
  have := b 2 le_rfl
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

end
end CubicHP.Ratio.Frontier
