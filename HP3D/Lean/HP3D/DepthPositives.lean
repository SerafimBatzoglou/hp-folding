module

public import HP3D.DepthMargin

/-! Telescope the positive gap counts over disjoint scheduled subwords. This does not require disjoint polar excursions outside those subwords. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


variable {n B P : ℕ} {b : Gaps} {u : Fin n → Gaps}

theorem Schedule.positives_le (h : Schedule u B P b) :
    ∑ i, positives (u i) ≤ positives b := by
  let F (i : ℕ) := positives (b.take (i*B))
  have g (i : Fin n) : positives (u i)+F i.val ≤ F (i.val+1) := by
    obtain ⟨x,y,e,l,r⟩ := h.place i
    have k : positives (x.take (i.val*B)) ≤ positives x := by
      have := positives_add (x.take (i.val*B)) (x.drop (i.val*B))
      rw [List.take_append_drop] at this
      omega
    unfold F
    rw [e,List.append_assoc,List.take_append_of_le_length (by omega),
      ← List.append_assoc,List.take_append,List.take_of_length_le (l:=x++u i)
        (by rw [List.length_append]; omega),positives_add,positives_add]
    omega
  have a := sum_le_sum (s:=univ) (fun i _ => g i)
  rw [sum_add_distrib,Fin.sum_univ_eq_sum_range F,Fin.sum_univ_eq_sum_range (fun i => F (i+1))] at a
  have q := (sum_range_succ F n).symm.trans (sum_range_succ' F n)
  have z : F n = positives b := by
    unfold F
    rw [List.take_of_length_le (by have := h.size; omega)]
  omega

end HP3D.Profile.Runs.Depth
