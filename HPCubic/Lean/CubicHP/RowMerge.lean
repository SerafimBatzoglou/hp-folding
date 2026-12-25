module

public import CubicHP.RowSlots

/-! Combine the two lists of slots. The cut ledger is invariant under
any permutation, including the chronological merge after reversal. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit
open Finset

abbrev Merged := List (Bool × Slot)

def origin (xs ys : List Slot) : Merged :=
  xs.map (Prod.mk false) ++ ys.map (Prod.mk true)

def slot (z : Merged) (j : ℕ) := z[j]?.getD (false,⟨0,0,false,0⟩)

def roll (xs ys : List Slot) (z : Merged) : Slide.Roll :=
  ⟨xs.length,ys.length,fun j => (slot z j).1,fun j => (slot z j).2.cost,
    fun j => (slot z j).2.bonus⟩

theorem at_all (z : Merged) : (List.range z.length).map (slot z) = z := by
  apply List.ext_getElem (by simp)
  intro i _ b
  simp [slot,List.getElem?_eq_getElem b]

variable {z : Merged} {xs ys : List Slot}

theorem combined (m : z.Perm (origin xs ys)) (f : Slot → ℕ) (b : Bool) :
    Slide.mass ((roll xs ys z).part b) (fun j => f (slot z j).2) =
    ((if b then ys else xs).map f).sum := by
  let g := fun p : Bool × Slot => if p.1 = b then f p.2 else 0
  have a : (roll xs ys z).size = z.length := by
    simpa [roll,Slide.Roll.size,origin] using m.length_eq.symm
  unfold Slide.mass Slide.Roll.part Slide.row
  rw [sum_filter,a]
  change (∑ i ∈ range z.length, g (slot z i)) = _
  rw [← List.toFinset_range,List.sum_toFinset _ List.nodup_range]
  change ((List.range z.length).map (g ∘ slot z)).sum = _
  rw [← List.map_map,at_all,(m.map g).sum_eq]
  cases b <;> simp [origin,g,Function.comp_def]

theorem parts (m : z.Perm (origin xs ys)) (b : Bool) :
    ((roll xs ys z).part b).card = (if b then ys else xs).length := by
  simpa [Slide.mass,List.map_const'] using combined m (fun _ => 1) b

theorem merged_max (m : z.Perm (origin xs ys)) (x : ∀ t ∈ xs, t.bonus ≤ 9)
    (y : ∀ t ∈ ys, t.bonus ≤ 9) : ∀ j < (roll xs ys z).size, (roll xs ys z).bonus j ≤ 9 := by
  intro j h
  have a : j < z.length := by
    rw [m.length_eq]
    simpa [origin] using (show j < xs.length + ys.length from h)
  have r : slot z j ∈ origin xs ys := by
    apply m.mem_iff.mp
    simp [slot,List.getElem?_eq_getElem a]
  rcases List.mem_append.mp r with e|e
  · obtain ⟨t,q,u⟩ := List.mem_map.mp e
    change (slot z j).2.bonus ≤ 9
    rw [← u]; exact x t q
  · obtain ⟨t,q,u⟩ := List.mem_map.mp e
    change (slot z j).2.bonus ≤ 9
    rw [← u]; exact y t q

end CubicHP.Ratio.Frontier.Interval.Edit
