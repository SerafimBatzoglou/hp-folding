module

public import CubicHP.LinkApart

/-! The tip-clearance and box bounds extend to the padded cores.
    This accounts also for other strands' polar tips. -/
@[expose] public section
namespace CubicHP.Build

variable {g m : ℕ} {ts : List Placed} {v t : Placed} {b : Cell}

theorem Parked.padded_box (h : Parked g m {r | Bound g r} ts) (hv : v ∈ ts)
    (hb : b ∈ v.padded) : Bound g b.2.2 ∧ -4 ≤ b.2.1 ∧ b.2.1 ≤ 94*((m:ℤ)+1) := by
  have a := h.legal v hv
  rcases part_mem.mp hb with rfl|rfl|mem
  · exact ⟨a.left_bound,show (-4:ℤ) ≤ -1 by decide,show (-1:ℤ) ≤ 94*((m:ℤ)+1) by omega⟩
  · have := a.low
    have := a.high
    exact ⟨a.right_bound,show -4 ≤ v.last+1 by omega,show v.last+1 ≤ 94*((m:ℤ)+1) by omega⟩
  · exact h.inside b (List.mem_flatMap.mpr ⟨v,hv,mem⟩)

theorem Parked.padded_clear {S : Set Rail} (h : Parked g m S ts)
    (ht : t ∈ ts) (hv : v ∈ ts) (hb : b ∈ v.padded) :
    (b.2.2 = t.left → -1 ≤ b.2.1) ∧ (b.2.2 = t.right → b.2.1 ≤ t.last+1) := by
  have := (h.legal t ht).low
  have := (h.legal v hv).low
  rcases part_mem.mp hb with rfl|rfl|mem
  · simp only [Placed.start]
    omega
  · simp only [Placed.stop]
    refine ⟨fun _ => by omega,fun e => ?_⟩
    rw [List.inj_on_of_nodup_map h.stops hv ht e]
  · obtain ⟨l,r⟩ := h.clear t ht b (List.mem_flatMap.mpr ⟨v,hv,mem⟩)
    exact ⟨fun e => by have := l e; omega,fun e => by have := r e; omega⟩

end CubicHP.Build
