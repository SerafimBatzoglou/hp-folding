module

public import CubicHP.PaddedBox

/-! The straight rays use the clearance at the tips. All remaining
    cells lie either beyond the two end planes or above the box. -/
@[expose] public section
namespace CubicHP.Build

namespace Exterior
variable {g m : ℕ} {ts : List Placed} {t u v : Placed} {i j : Cell}

theorem away (n : ts.length = 6*g) (h : Parked g m {r | Bound g r} ts)
    (a : t ∈ ts) (b : u ∈ ts) (c : v ∈ ts)
    (hi : i ∈ join g m ts t u) (hj : j ∈ v.padded) : i.2 ≠ j.2 := by
  intro e
  have p := paired n (h.legal t a) (h.legal u b)
  have := ranks n t u
  obtain ⟨⟨_,y,_,_⟩,low,high⟩ := h.padded_box c hj
  unfold join at hi
  rcases Arm.split_bridge hi with m'|m'|m'
  · rcases List.mem_append.mp m' with r|r
    · obtain ⟨d,k,_,eq⟩ := Arm.on_ray r
      rw [e] at eq
      have z := (h.padded_clear a c hj).2 (congrArg Prod.snd eq)
      rw [eq] at z
      change d ≤ t.last+1 at z
      exact not_lt_of_ge z k
    · have eq := (p.out.on_wing r).1
      rw [e] at eq
      change j.2.1 = 100*((m:ℤ)+1)+1+exitRank ts t at eq
      omega
  · have eq := (Arm.Pair.on_span m').2.2
    rw [e] at eq
    rw [eq] at y
    change top g m ts t u ≤ 100*((g:ℤ)+1) at y
    have k : 100*((g:ℤ)+1)+1 < top g m ts t u := p.out.high
    omega
  · rcases List.mem_append.mp m' with r|r
    · obtain ⟨d,k,_,eq⟩ := Arm.on_ray r
      rw [e] at eq
      have z := (h.padded_clear b c hj).1 (congrArg Prod.snd eq)
      rw [eq] at z
      change -1 ≤ -d at z
      change 1 < d at k
      omega
    · have eq := (p.inn.on_wing r).1
      rw [e] at eq
      change j.2.1 = -(10+entryRank ts u) at eq
      omega

end Exterior

end CubicHP.Build
