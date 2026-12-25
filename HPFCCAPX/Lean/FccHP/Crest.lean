module

public import FccHP.Invert

/-! Recenter a face at the black base of a peak. The height at the
origin is zero. Every column has a black exit, followed by a clear
white site, so there is room for no second black point two steps out. -/
@[expose] public section
namespace FccHP
variable {w : Word} {f : Fold w} {x d v p q : Site} {l u h : ℤ → ℤ}
  {N n k M : ℕ} {z j r : ℤ}

def relative (u : ℤ → ℤ) (z r : ℤ) := u (z+r)-u z

theorem Slope.relative' (a : Slope u) (z : ℤ) : Slope (relative u z) := by
  intro r
  have := a (z+r)
  unfold relative
  rw [← add_assoc]
  omega

theorem grid_recenter (x d v p : Site) (u : ℤ → ℤ) (z j r b : ℤ) :
    grid (grid x d v p z j (u z)) d v p r b (relative u z r) =
      grid x d v p (z+r) (j+b) (u (z+r)) := by
  simp only [grid,relative,add_zsmul,sub_zsmul]
  abel

namespace Fold

structure Crest (f : Fold w) (x d v p q : Site) (n : ℕ) (h : ℤ → ℤ) : Prop where
  frame : Frame d v p q
  slope : Slope h
  zero : h 0 = 0
  back : h (-1) = 0
  ahead : ∀ r, 1 ≤ r → r ≤ 4 → h r = -1
  side : ∀ r j, Small n r → Small n j →
    f.Exit d (grid x d v p r j (h r)) ∧ f.Clear (grid x d v p r j (h r)+d)

namespace Bounded
variable (a : f.Bounded x d v p q N k M l u)

include a in
theorem after_peak (len : 800 ≤ k) (mz : Panel.Margin N 10 z) (mark : Marker l u z)
    (lo : 1 ≤ r) (hi : r ≤ 4) : relative u z r = -1 := by
  unfold Panel.Margin at mz
  have first := (a.toRising.pattern (z := z) (by unfold Deep; omega)).1
  rw [flag,ite_eq_left mark] at first
  have eq : u (z+r) = u (z+1) := by
    apply const_interval (by omega)
    intro t lt hi'
    have free : ¬ Marker l u t := by
      intro bad
      have := a.toStrip.spacing (by unfold InRows; omega) (by unfold InRows; omega)
        mark bad (by omega)
      omega
    rw [(a.toRising.pattern (z := t) (by unfold Deep; omega)).1,flag,ite_eq_right free,sub_zero]
  unfold relative
  omega

theorem crest (len : 800 ≤ k) (mz : Panel.Margin N (n+10) z)
    (mj : Panel.Margin N n j) (mark : Marker l u z) :
    f.Crest (a.slab.top.base z j) d v p q n (relative u z) := by
  unfold Panel.Margin at mz mj
  have pk := (a.toStrip.peaks (by omega) mark).1
  have pre : u z = u (z-1) := pk.1
  refine ⟨a.slab.frame,a.slab.high.relative' _,by simp [relative],
    by unfold relative; rw [← sub_eq_add_neg,pre,sub_self],?_,?_⟩
  · exact fun _ lo hi => a.after_peak len (by unfold Panel.Margin; omega) mark lo hi
  · intro r b sr sb
    unfold Small at sr sb
    have m : Small N (z+r) := by unfold Small; omega
    have g : Small N (j+b) := by unfold Small; omega
    rw [Slab.top_base,grid_recenter]
    exact ⟨(a.slab.columns _ _ m g).high,(a.slab.top.clean_outer m g).clear⟩

end Bounded

namespace Crest
variable (a : f.Crest x d v p q n h)

include a in
theorem separation (mr : Small n r) (mj : Small n j) {i : ℤ}
    (black : grid x d v p r j i ∈ f.black) (above : h r < i) : h r+3 ≤ i := by
  obtain ⟨e,g⟩ := a.side _ _ mr mj
  by_contra no
  rcases (show i = h r+1 ∨ i = h r+1+1 by omega) with eq|eq
  · rw [eq,grid_normal] at black
    exact e.2 black
  · rw [eq,grid_normal,grid_normal] at black
    exact e.2 (g.between a.frame.normal black (by rw [add_neg_cancel_right]; exact e.1))

end Crest
end Fold
end FccHP
