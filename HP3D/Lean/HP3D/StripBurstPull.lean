module

public import HP3D.StripBurstDebt

/-! All positive-age requests of both children are funded by a single shift and an exactly checked addition. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Burst.Lane
open HP3D.Wide

/-- Increase the stored credit uniformly while dropping the first age block. -/
def pull (d : ℤ) (v : ℕ) := skip 20 350 v + fill 20 8400 (d+1200).toNat
def parent (d : ℤ) (w v : ℕ) := merge 20 8400 w (pull d v)

variable {v w u s : ℕ} {x y z : Bool} {d : ℤ}

theorem bill_bounds (x y z : Bool) : -1200 ≤ bill10 x y z ∧ bill10 x y z ≤ 800 := by
  cases x <;> cases y <;> cases z <;> decide +kernel

theorem fits_price (h : d ≤ 800) : (d+1200).toNat < bias 20 := by
  change _ < 1048576
  omega

theorem valid_pull (a : Valid v) (h : d ≤ 800) (c : clean 20 8400 (pull d v)) :
    Valid (pull d v) :=
  added (shifted a 350) (filled _ (fits_price h)) c

theorem pending (a : Valid v) (l : -1200 ≤ d) (h : d ≤ 800) :
    Waits d (due (pull d v)) (due v) := by
  rintro n p j r ⟨m,t,g⟩
  have b : n<24 := by omega
  have e := inside p b t
  refine ⟨r+d,⟨b,t,?_⟩,le_rfl⟩
  rw [pull,(adding (shifted a 350) (filled _ (fits_price h))).2 _ e,skipped,
    filling e ((fits_price h).trans (small 20).2.1),← next]
  exact g.pull l

theorem waits (a : Valid v) (b : Valid w) (l : -1200 ≤ d) (h : d ≤ 800)
    (c : clean 20 8400 (pull d v)) (g : Contains v u) :
    Waits d (due (parent d w v)) (due u) := by
  intro n p j r f
  obtain ⟨r',k,q⟩ := pending a l h _ _ _ _ (g _ _ _ _ f)
  exact ⟨r',(both b (valid_pull a h c)).2 _ _ _ _ k,q⟩

theorem carry_both (a : Valid v) (b : Valid w) (e : Valid s)
    (c : clean 20 8400 (pull (bill10 x y z) (merge 20 8400 v w))) :
    let t := parent (bill10 x y z) s (merge 20 8400 v w)
    Valid t ∧ Contains t s ∧ Waits (bill10 x y z) (due t) (due v) ∧
      Waits (bill10 x y z) (due t) (due w) := by
  obtain ⟨l,h⟩ := bill_bounds x y z
  have m := merged a b
  have q := valid_pull m h c
  exact ⟨merged e q,(both e q).1,waits m e l h c (both a b).1,waits m e l h c (both a b).2⟩

/-- Smoke test at all 8,400 fields, including the price floor and a carried maximum. -/
theorem full_width :
    let v := fill 20 8400 700000
    let w := fill 20 8400 600000
    let t := parent (-1028) w (merge 20 8400 v w)
    check 20 8400 t = true ∧ digit 20 t 0 = 700172 ∧
      digit 20 t 8049 = 700172 ∧ digit 20 t 8050 = 600000 ∧ digit 20 t 8399 = 600000 ∧
      clean 20 8400 (pull 742 (fill 20 8400 1048575)) = false := by
  decide +kernel

end Burst.Lane

end Detour.Library
end HP3D.Profile.Runs.Strip
