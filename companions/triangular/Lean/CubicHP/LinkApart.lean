module

public import CubicHP.Link

/-! Distinct outputs and distinct inputs suffice, even if one
    connector ends on the strand where the next begins. -/
@[expose] public section
namespace CubicHP.Build

namespace Exterior
variable {g m : ℕ} {ts : List Placed} {t u v w : Placed} {S : Set Rail}

theorem apart (n : ts.length = 6*g) (h : Parked g m S ts)
    (a : t ∈ ts) (b : u ∈ ts) (c : v ∈ ts) (d : w ∈ ts) (ac : t ≠ v) (bd : u ≠ w)
    {i j : Cell} (hi : i ∈ join g m ts t u) (hj : j ∈ join g m ts v w) : i.2 ≠ j.2 := by
  have nr : t.right ≠ v.right := fun e => ac (List.inj_on_of_nodup_map h.stops a c e)
  have nl : u.left ≠ w.left := fun e => bd (List.inj_on_of_nodup_map h.starts b d e)
  have mr := List.mem_map_of_mem (f := Placed.right) a
  have mv := List.mem_map_of_mem (f := Placed.right) c
  have ml := List.mem_map_of_mem (f := Placed.left) b
  have mw := List.mem_map_of_mem (f := Placed.left) d
  refine (paired n (h.legal t a) (h.legal u b)).apart (paired n (h.legal v c) (h.legal w d))
    (ordered rfl mr mv nr (100*((m:ℤ)+1)+1) rfl rfl)
    (ordered rfl ml mw nl 10 rfl rfl) rfl ?_ hi hj
  exact fun e => rank_ne mr mv nr (add_left_cancel
    (show shelf g + 1 + exitRank ts t = shelf g + 1 + exitRank ts v from e))

end Exterior

end CubicHP.Build
