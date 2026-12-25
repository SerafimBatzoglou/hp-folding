module

public import CubicHP.Shell

/-! A fixed ordering of all possible outlets, independent of which
ones are used. Their new lane and bend height orders are opposite. -/
@[expose] public section
namespace CubicHP.Ratio.Grid

def pack (k i j : ℤ) := i*k + j

theorem pack_lt {k i j a b : ℤ} (h : i < a) (l : 0 ≤ j ∧ j < k) (r : 0 ≤ b) :
    pack k i j < pack k a b := by
  have t := Int.mul_le_mul_of_nonneg_right (show i+1 ≤ a by omega) (show 0 ≤ k by omega)
  rw [add_mul,one_mul] at t
  unfold pack
  omega

theorem pack_eq {k i j a b : ℤ} (p : 0 ≤ j ∧ j < k) (q : 0 ≤ b ∧ b < k)
    (e : pack k i j = pack k a b) : i = a ∧ j = b := by
  rcases lt_trichotomy i a with h|rfl|h
  · exact (ne_of_lt (pack_lt h p q.1) e).elim
  · simp [pack] at e
    exact ⟨rfl,e⟩
  exact (ne_of_gt (pack_lt h q p.1) e).elim

def Face.tag (f : Face) : ℤ := 2 * (f.axis.val : ℤ) + if f.pos then 1 else 0

theorem Face.tag_bounds (f : Face) : 0 ≤ f.tag ∧ f.tag < 6 := by
  have h : f.axis.val < 3 := f.axis.isLt
  unfold tag
  split <;> omega

theorem Face.tag_inj {f g : Face} (e : f.tag = g.tag) : f = g := by
  obtain ⟨i,s⟩ := f
  obtain ⟨j,t⟩ := g
  have h : i = j := Fin.ext (by cases s <;> cases t <;> simp [tag] at e <;> omega)
  subst j
  cases s <;> cases t <;> simp [tag] at *

namespace Outlet

def width (B : ℤ) := B+2+(2*B)*(2*B)
def outer (B : ℤ) := 3 * width B
def limit (B : ℤ) := 7 * outer B

variable {B : ℤ} (a : Outlet B)

def key := B+1 + pack (2*B) (a.u+B) (a.v+B)
def level := outer B - a.key

theorem key_bound : B < a.key ∧ a.key < width B := by
  have x := a.lane
  have y := a.tail
  have p := Int.mul_nonneg (show 0 ≤ a.u + B by omega) (show 0 ≤ 2*B by omega)
  have q := pack_lt (k := 2*B) (i := a.u+B) (j := a.v+B) (a := 2*B) (b := 0)
    (by omega) (by omega) le_rfl
  unfold key width pack at *
  omega

theorem order {a b : Outlet B} (h : a.u < b.u) : a.key < b.key := by
  have := a.tail
  have := b.tail
  exact add_lt_add_right (pack_lt (by omega) (by omega) (by omega)) _

theorem identify {a b : Outlet B} (face : a.f = b.f) (e : a.key = b.key) : a = b := by
  have := a.tail
  have := b.tail
  unfold key at e
  obtain ⟨i,j⟩ := pack_eq (by omega) (by omega) (add_left_cancel e)
  have p : a.u = b.u := by omega
  have q : a.v = b.v := by omega
  cases a
  cases b
  congr

theorem heights : B < a.key ∧ a.key < a.level ∧ a.level < outer B := by
  have := a.positive
  have h := a.key_bound
  unfold level outer
  omega

def shifted : Outlet (outer B) where
  f := a.f
  u := a.key
  v := a.v
  lane := by have := a.positive; have := a.heights; omega
  tail := by have := a.heights; have := a.tail; omega

theorem apart {a b : Outlet B} (ne : a ≠ b) : a.shifted.Apart b.shifted :=
  fun e h => ne (identify e h)

def radius := outer B + pack (outer B) a.f.tag a.key

theorem radius_bound : outer B < a.radius ∧ a.radius ≤ limit B := by
  have := a.heights
  have := a.positive
  have t := a.f.tag_bounds
  have lo := Int.mul_nonneg t.1 (show 0 ≤ outer B by omega)
  have hi := pack_lt (k := outer B) (j := a.key) (b := 0) t.2 (by omega) le_rfl
  unfold radius limit pack at *
  omega

theorem radius_inj {a b : Outlet B} (e : a.radius = b.radius) : a = b := by
  have := a.heights
  have := b.heights
  have := a.positive
  unfold radius at e
  obtain ⟨p,q⟩ := pack_eq (by omega) (by omega) (add_left_cancel e)
  exact identify (Face.tag_inj p) q

end Outlet
end CubicHP.Ratio.Grid
