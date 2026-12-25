module

public import HP3D.Rebates

/-! Apply the local pairing account to the actual credited H sites
of the vacancy sheet. This retains a separate account for
additional edges between repairs. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide
namespace Release
variable {s : Slide} {a : Gaps} {r : ℕ} {i : Ix} {B : Finset Site}
variable (h : r+s.len ≤ a.length)

def holes := (s.grid.filter (removed h)).image old
def saves := s.grid.filter (singly h)

theorem in_holes : old i ∈ holes h ↔ i ∈ s.grid ∧ removed h i := by
  simp [holes,old_inj.eq_iff]

theorem holes_sub : holes h ⊆ s.plane := by
  rw [s.plane_eq]; exact image_mono old (filter_subset ..)

theorem free_next (v : singly h i) : Slide.retained i ∉ holes h := by
  obtain ⟨g,p,_⟩ := v
  have e := inner_ok g
  have n := later_kept h (index_ok g).1 e p
  intro z
  obtain ⟨⟨k,x⟩,f,w⟩ := mem_image.mp z
  have u := site_injective w
  have b : color k = color i.1 := congrFun u 1
  have c : level k = level i.1 := congrFun u 2
  have q : (x:ℤ) = later i.1 i.2 := congrFun u 0
  have y := (mem_filter.mp f).2
  change ¬s.band x ∨ lost h k x at y
  rw [Slide.unique b c,q] at y
  exact n (y.resolve_left (not_not.mpr e.2))

theorem kept_all (b : pays s (finalChart h) B) : s.plane \ holes h ⊆ B := by
  intro z e
  obtain ⟨l,f⟩ := mem_sdiff.mp e
  rw [s.plane_eq] at l
  obtain ⟨i,v,rfl⟩ := mem_image.mp l
  rw [in_holes,not_and] at f
  have g := f v
  unfold removed at g
  push Not at g
  exact retained h b (grid_mem.mp v).1 g.1 g.2

theorem saved_all (b : pays s (finalChart h) B) :
    Restored (saves h) old moved Slide.retained upper s.plane B (holes h) := by
  refine ⟨?_,?_,?_,fun _ l => upper_in (mem_filter.mp l).2.1,
    fun i _ => regular i,fun i _ => recovered i,fun i _ => refund i,
    old_inj.injOn,moved_inj.injOn,fun i _ => different i,fun i _ j _ => no_reverse i j⟩
  · intro i f
    obtain ⟨l,_,v,_⟩ := mem_filter.mp f
    exact (in_holes h).mpr ⟨l,.inr v⟩
  · intro i f
    obtain ⟨l,g,v,d⟩ := mem_filter.mp f
    exact mem_sdiff.mpr ⟨displaced_at h b (grid_mem.mp l).1 (inner_ok g) v d,moved_not _ _⟩
  intro i f
  have e := (mem_filter.mp f).2
  exact mem_sdiff.mpr ⟨retained_in e.1,free_next h e⟩

theorem ledger :
    18*((holes h).card:ℝ) - 4*(saves h).card + (∑ i ∈ s.grid, rebate h i) ≤
      (∑ i ∈ s.grid, s.pay a r i) + 18*s.N := by
  have e : (∑ i ∈ s.grid, cost h i) = 18*((holes h).card:ℝ) - 4*(saves h).card := by
    rw [holes,saves,card_image_of_injective _ old_inj]
    simp only [cost,sum_sub_distrib,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,
      Nat.cast_zero,mul_sum]
    congr 1 <;> apply sum_congr rfl <;> intro i _ <;> split <;> simp
  rw [← e]; exact total_paid h

theorem baseline :
    let b := Profile.segment a r s.len
    7*(s.len:ℝ) + 2*positives b + (∑ i ∈ s.grid, rebate h i) ≤
      2*value 6 b + (∑ i ∈ s.grid, s.pay a r i) + 36*s.w + 54*s.N := by
  obtain ⟨B,u,b⟩ := earnings_after h
  have z := (saved_all h b).loss (holes_sub h) (kept_all h b) (fun _ e => max_degree e)
  have := s.plane_min
  have := Profile.size h
  unfold credit gain price at u
  have e : 7*s.len + 2*positives (Profile.segment a r s.len) + 4*(saves h).card ≤
      2*value 6 (Profile.segment a r s.len) + 18*(holes h).card + 36*(s.w+s.N) := by omega
  dsimp only
  have f := Nat.cast_le (α:=ℝ) |>.mpr e
  push_cast at f
  linarith only [f,ledger h]

end Release
end
end HP3D.Lower.Patch
