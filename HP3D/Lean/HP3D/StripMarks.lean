module

public import HP3D.StripCharge

/-! Read a bit mask as the retained H sites, separate from the possibly unbounded reservation represented by the same mask. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour
noncomputable section

def atSite (i : ℕ) := site (point i)

def marks (m : ℕ) : Finset Site :=
  ((range m).filter (fun i => m.testBit i)).image atSite

variable {x : Site} {i m n : ℕ}

theorem marked : x ∈ marks m ↔ ∃ i, m.testBit i ∧ atSite i = x := by
  simp only [marks,mem_image,mem_filter,mem_range]
  constructor
  · rintro ⟨i,⟨_,e⟩,h⟩
    exact ⟨i,e,h⟩
  rintro ⟨i,h,e⟩
  exact ⟨i,⟨Nat.lt_two_pow_self.trans_le (Nat.ge_two_pow_of_testBit h),h⟩,e⟩

theorem at_mark : atSite i ∈ marks m ↔ m.testBit i = true := by
  rw [marked]
  constructor
  · rintro ⟨k,h,e⟩
    exact inj (site_injective e) ▸ h
  exact fun h => ⟨_,h,rfl⟩

theorem single_mark (i : ℕ) : marks (bit i) = {atSite i} := by
  ext v
  simp [marked,bit,Nat.shiftLeft_eq,Nat.testBit_two_pow,eq_comm]

theorem join_marks (m n : ℕ) : marks (m ||| n) = marks m ∪ marks n := by
  ext v
  simp only [marked,mem_union,Nat.testBit_or,Bool.or_eq_true,or_and_right,exists_or]

theorem marks_sub (e : m &&& n = m) : marks m ⊆ marks n := by
  intro x h
  obtain ⟨i,k,rfl⟩ := marked.mp h
  rw [at_mark]
  have d := congrArg (fun a : ℕ => a.testBit i) e
  simpa [Nat.testBit_and,k] using d

theorem limit_bit (h : m < bit n) (p : m.testBit i = true) : i < n := by
  rw [bit,Nat.shiftLeft_eq,one_mul] at h
  by_contra! u
  rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by decide) u))] at p
  contradiction

end
end Detour

end HP3D.Profile.Runs.Strip
