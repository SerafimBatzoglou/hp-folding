module

public import CubicHP.Network

/-! Unrestricted pairing on a common cube. The capacity depends only
on that cube, independently of the number of participating outlets. -/
@[expose] public section
namespace CubicHP.Ratio.Grid.Outlet

def cap (B : ℤ) := 2 * (cube (limit B)).card + 3

variable (B : ℤ)

def shells : Network (fun a : Outlet B => a.shifted.tip) (cube (outer B)) (cap B) where
  zone a b := a.shifted.shell b.shifted a.radius
  clear a _ _ h g := shell_inside a.radius_bound.1 h (mem_cube.mp g)
  apart _ _ _ _ ac ad bc bd _ h g :=
    shell_disjoint (fun e => ac (radius_inj e)) (apart ac) (apart ad) (apart bc) (apart bd) h g
  wire a _ ne n h par := by
    apply shell_wire (apart ne) a.radius_bound.1
    · intro x hx
      exact mem_cube.mpr ((mem_cube.mp hx).mono a.radius_bound.2)
    · unfold cap at h
      omega
    · exact par

def cost (B : ℤ) := Network.extra (cap B) (cube (outer B)).card

theorem tip_mem (a : Outlet B) : a.tip ∈ a.ramp := by
  obtain ⟨_,_,h⟩ := a.ramp_reach
  rw [← h.start]
  exact h.inside _ (Nat.zero_le _)

def network : Network (fun a : Outlet B => a.tip) (cube B) (cost B) := by
  by_cases h : B ≤ outer B
  · exact (shells B).extend (f := id) (arm := ramp) (D := cube (outer B))
      ⟨Function.injective_id,fun _ hx => mem_cube.mpr ((mem_cube.mp hx).mono h),
        fun a _ hx => mem_cube.mpr (a.ramp_inside hx),
        fun a _ hx => mem_cube.mpr (a.ramp_inside hx),
        fun a _ hx hy => a.ramp_start hx (mem_cube.mp hy),
        fun _ _ _ => ramp_unique, ramp_reach⟩
  have no (a : Outlet B) : False := by have := a.heights; omega
  exact ⟨fun _ _ => ∅,fun a => (no a).elim,fun a => (no a).elim,fun a => (no a).elim⟩

end CubicHP.Ratio.Grid.Outlet
