module

public import FccHP.Slab

/-! The two faces share one description when each is oriented outwards.
The axial and row indices are identical on the two faces. -/
@[expose] public section
namespace FccHP.Fold

variable {w : Word} {f : Fold w} {N : ℕ} {x y d v p q : Site} {l u : ℤ → ℤ}
  {z j z' j' : ℤ}

structure Panel (f : Fold w) (N : ℕ) where
  origin : Site
  normal : Site
  axis : Site
  forward : Site
  backward : Site
  height : ℤ → ℤ
  frame : Frame normal axis forward backward
  clean : f.Clean (3*N+6) origin
  start : Small 2 (height 0)
  slope : Slope height
  edge : ∀ z j, Small N z → Small N j →
    f.Exit normal (grid origin normal axis forward z j (height z))

namespace Panel
variable (a : f.Panel N)

def base (z j : ℤ) := grid a.origin a.normal a.axis a.forward z j (a.height z)
def outer (z j : ℤ) := a.base z j + a.normal
abbrev Pair (z j : ℤ) (y : Site) := y = a.base z j ∨ y = a.outer z j

theorem outer_grid (z j : ℤ) :
    a.outer z j = grid a.origin a.normal a.axis a.forward z j (a.height z+1) :=
  (grid_normal _ _ _ _ _ _ _).symm

theorem unique (s : a.Pair z j y) (t : a.Pair z' j' y) : z = z' ∧ j = j' := by
  have h {i k : ℤ} (eq : grid a.origin a.normal a.axis a.forward z j i =
      grid a.origin a.normal a.axis a.forward z' j' k) : z = z' ∧ j = j' :=
    ⟨(a.frame.grid_eq eq).1,(a.frame.grid_eq eq).2.1⟩
  simp only [Pair,outer_grid,base] at s t
  rcases s with s|s <;> rcases t with t|t <;> exact h (s.symm.trans t)

theorem colors (sz : Small N z) (sj : Small N j) :
    a.base z j ∈ f.black ∧ a.outer z j ∉ f.black := a.edge z j sz sj

theorem mixed (sz : Small N z) (sj : Small N j) :
    a.outer z j ∈ f.opps (a.base z j) :=
  (a.edge z j sz sj).opp a.frame.normal

theorem base_axial (z j : ℤ) : a.base z (j+1) = a.base z j+a.axis :=
  grid_axial _ _ _ _ _ _ _

theorem base_prev (z j : ℤ) : a.base z (j-1) = a.base z j-a.axis := by
  have h := a.base_axial z (j-1)
  rw [sub_add_cancel] at h
  rw [h,add_sub_cancel_right]

theorem flat_step (e : a.height (z+1) = a.height z) (j : ℤ) :
    a.base (z+1) j = a.base z j + a.forward := by
  rw [base,base,e,grid_up]

theorem drop_step (e : a.height (z+1) = a.height z-1) (j : ℤ) :
    a.base (z+1) j = a.base z j + a.forward - a.normal := by
  rw [base,base,e,grid_back,grid_up]

theorem sealed (sz : Small N z) (sj : Small N j)
    (pad : -(N : ℤ) < j ∧ j < N) : f.Sealed (a.base z j) a.normal := by
  have c := a.clean.shift (s := 4) (a.frame.grid_box a.origin sz sj (a.slope.control a.start sz))
  have e := a.mixed sz sj
  apply seal_pair a.frame c.clear
    (c.shift (s := 2) (adj_box (adj_add a.frame.normal _))).clear (f.mem_opps.mp e).2
  have pair (k : ℤ) (s : Small N k) :
      f.Same (a.base z j) (a.base z k) ∧ f.Same (a.base z j+a.normal) (a.base z k+a.normal) :=
    ⟨iff_of_true (a.colors sz sj).1 (a.colors sz s).1,
      iff_of_false (a.colors sz sj).2 (a.colors sz s).2⟩
  rintro t (rfl|rfl)
  · have k := pair (j+1) (by unfold Small; omega)
    rw [base_axial] at k
    exact k
  · have k := pair (j-1) (by unfold Small; omega)
    rw [base_prev,sub_eq_add_neg] at k
    exact k

end Panel

namespace Slab
variable (a : f.Slab x d v p q N l u)

def top (a : f.Slab x d v p q N l u) : f.Panel N :=
  ⟨x,d,v,p,q,u,a.frame,a.clean,by unfold Small; rw [a.high0]; decide,
    a.high,fun _ _ h k => (a.columns _ _ h k).high⟩

def bottom (a : f.Slab x d v p q N l u) : f.Panel N := by
  refine ⟨x,-d,v,p-d,q-d,fun z => 0-z-l z,a.frame.invert,a.clean,?_,a.low.dual 0,?_⟩
  · have h := a.low0
    unfold Small
    dsimp
    omega
  · intro r s m k
    have eq : grid x (-d) v (p-d) r s (0-r-l r) = grid x d v p r s (l r) := by
      rw [grid,grid,zsmul_sub,zsmul_neg,sub_zsmul,sub_zsmul,zero_zsmul]
      abel
    rw [eq]
    exact (a.columns _ _ m k).low

theorem top_base (z j : ℤ) : a.top.base z j = grid x d v p z j (u z) := rfl

theorem bottom_base (z j : ℤ) : a.bottom.base z j = grid x d v p z j (l z) := by
  change grid x (-d) v (p-d) z j (0-z-l z) = _
  rw [grid,grid,zsmul_sub,zsmul_neg,sub_zsmul,sub_zsmul,zero_zsmul]
  abel

theorem top_outer (z j : ℤ) : a.top.outer z j = grid x d v p z j (u z+1) :=
  (grid_normal _ _ _ _ _ _ _).symm

theorem bottom_outer (z j : ℤ) : a.bottom.outer z j = grid x d v p z j (l z-1) := by
  rw [Panel.outer,a.bottom_base,grid_back]
  rfl

end Slab
end FccHP.Fold
