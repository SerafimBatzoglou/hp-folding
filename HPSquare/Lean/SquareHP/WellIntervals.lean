module

public import SquareHP.LabelTest

/-! Interval geometry in physical order from left to right. The well
    labels can be in either input order. -/
@[expose] public section
namespace SquareHP.Strip.Section
variable {s t u v b c f l r : Section} {Z a d e : ℤ}

theorem Within.trans (h : s.Within t d) (g : t.Within u e) : s.Within u (d+e) := by
  unfold Within at *
  omega

theorem Within.weaken (h : s.Within t d) (g : d ≤ e) : s.Within t e := by
  unfold Within at *
  omega

theorem Within.pair (h : s.Within t d) (g : s.Within u d)
    (w : 2*d+a ≤ s.hi-s.lo) : t.Overlap u a := by
  unfold Within at h g
  unfold Overlap
  omega

theorem Within.nearly_fills (h : c.Within f a) (short : f.hi-f.lo ≤ 513*Z)
    (long : 510*Z ≤ c.hi-c.lo) : f.Within c (3*Z+a) := by
  unfold Within at *
  omega

/-- The first, second and third wells are s, t, u, with dividers l and r.
    The core f is the interval between the two terminal squares. -/
structure Partition (f s l t r u : Section) (a : ℤ) : Prop where
  first : f.lo = s.lo
  left : s.hi = l.lo
  middle : l.hi = t.lo
  right : t.hi = r.lo
  final : r.hi = u.lo
  last : u.hi = f.hi
  leftWide : a ≤ l.hi-l.lo
  rightWide : a ≤ r.hi-r.lo
  order : l.hi ≤ r.lo

theorem Partition.slot (P : Partition f s l t r u a)
    (i : b.Within f a) (wide : a ≤ b.hi-b.lo)
    (left : ¬b.Overlap l a) (right : ¬b.Overlap r a) :
    b.Within s a ∨ b.Within t a ∨ b.Within u a := by
  have m := avoid_divider left wide P.leftWide
  have n := avoid_divider right wide P.rightWide
  obtain ⟨_,_,_,_,_,_,_,_,_⟩ := P
  unfold Within at *
  omega

theorem cover_pair (pos : 0 ≤ Z) (small : 0 ≤ a) (trim : a ≤ Z)
    (short : f.hi-f.lo ≤ 513*Z)
    (i : b.Within f a) (j : c.Within f a)
    (w : 510*Z ≤ b.hi-b.lo) (h : 510*Z ≤ c.hi-c.lo)
    (div : s.Within f 0) (width : 76*Z ≤ s.hi-s.lo) :
    b.Overlap c a ∧ b.Overlap s a ∧ c.Overlap s a := by
  have m := div.trans (i.nearly_fills short w)
  have n := div.trans (j.nearly_fills short h)
  have e : s.Within s (0+(3*Z+a)) := by unfold Within; omega
  exact ⟨m.pair n (by omega),m.pair e (by omega),n.pair e (by omega)⟩

theorem cover_token (pos : 0 ≤ Z) (small : 0 ≤ a) (trim : a ≤ Z)
    (short : f.hi-f.lo ≤ 513*Z)
    (i : c.Within f a) (w : 510*Z ≤ c.hi-c.lo)
    (well : s.Within f 0) (tip : b.Within s a) (width : 25*Z ≤ b.hi-b.lo) :
    b.Overlap c a ∧ b.Overlap s a ∧ c.Overlap s a := by
  have m := (tip.trans well).trans (i.nearly_fills short w)
  have n := tip.weaken (e := a+0+(3*Z+a)) (by omega)
  have e : b.Within b (a+0+(3*Z+a)) := by unfold Within; omega
  exact ⟨e.pair m (by omega),e.pair n (by omega),m.pair n (by omega)⟩

end SquareHP.Strip.Section
