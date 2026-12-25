module

public import SquareFold.DrawingClose

/-! Local conditions for safely adding two paths to a drawn prefix.
The translated free region must lie in the input region and be
disjoint from both paths. One arm can stay still during a turn. -/
@[expose] public section
namespace SquareFold.Drawing
open SquareHP Rung

structure Tile (f g : ℕ) (d e : ℤ) where
  a : Trail d
  b : Trail e
  x : ℤ
  y : ℤ
  startA : a.path 0 = left f
  startB : b.path 0 = right f
  endA : a.path d = offset x y (left g)
  endB : b.path e = offset x y (right g)
  apart : ∀ i j, 0 ≤ i → i ≤ d → 0 ≤ j → j ≤ e → a.path i ≠ b.path j
  inA : ∀ i, 0 < i → i ≤ d → free f (a.path i)
  inB : ∀ i, 0 < i → i ≤ e → free f (b.path i)
  outA : ∀ i p, 0 ≤ i → i ≤ d → free g p → a.path i ≠ offset x y p
  outB : ∀ i p, 0 ≤ i → i ≤ e → free g p → b.path i ≠ offset x y p
  room : ∀ p, free g p → free f (offset x y p)

namespace Tile
variable {f g : ℕ} {d e R : ℤ} (t : Tile f g d e) (p : Fill g (R-d-e))

def raised := p.toTrail.shift t.x t.y

theorem raised_start : (t.raised p).path 0 = t.a.path d := by
  change offset t.x t.y (p.path 0) = _
  rw [p.start,t.endA]

theorem raised_end : (t.raised p).path (R-d-e) = t.b.path e := by
  change offset t.x t.y (p.path _) = _
  rw [p.finish,t.endB]

def up := t.a.join (t.raised p) (t.raised_start p).symm (by
  intro i j l u v w
  rcases w.eq_or_lt with rfl|h
  · rw [raised_end]
    exact t.apart i e l u.le t.b.len le_rfl
  exact t.outA i _ l u.le (p.inside j v h))

theorem upA {i : ℤ} (h : i ≤ d) : (t.up p).path i = t.a.path i :=
  Trail.first _ _ h

theorem upP {i : ℤ} (h : d ≤ i) :
    (t.up p).path i = offset t.x t.y (p.path (i-d)) :=
  Trail.second _ _ (t.raised_start p).symm h

theorem upEnd : (t.up p).path (d+(R-d-e)) = t.b.reverse.path 0 := by
  have := p.len
  rw [t.upP p (by omega),show d+(R-d-e)-d=R-d-e by omega,p.finish,← t.endB]
  simp [Trail.reverse]

theorem upAway : (t.up p).Away t.b.reverse := by
  intro i j l u v w
  change (t.up p).path i ≠ t.b.path (e-j)
  by_cases h : i ≤ d
  · rw [t.upA p h]
    exact t.apart _ _ l h (by omega) (by omega)
  rw [t.upP p (by omega)]
  exact Ne.symm (t.outB (e-j) _ (by omega) (by omega)
    (p.inside (i-d) (by omega) (by omega)))

def wrapTrail : Trail R :=
  ((t.up p).join t.b.reverse (t.upEnd p) (t.upAway p)).rename (by omega)

theorem keepA {i : ℤ} (h : i ≤ d) : (t.wrapTrail p).path i = t.a.path i := by
  have := p.len
  exact (Trail.first (t.up p) t.b.reverse (by omega : i ≤ d+(R-d-e))).trans (t.upA p h)

theorem keepB {i : ℤ} (h : R-e ≤ i) : (t.wrapTrail p).path i = t.b.path (R-i) := by
  change (t.up p).concat t.b.reverse i = _
  rw [Trail.second _ _ (t.upEnd p) (by omega)]
  change t.b.path (e-(i-(d+(R-d-e)))) = _
  rw [show e-(i-(d+(R-d-e)))=R-i by omega]

theorem keepP {i : ℤ} (l : d ≤ i) (u : i ≤ R-e) :
    (t.wrapTrail p).path i = offset t.x t.y (p.path (i-d)) :=
  (Trail.first (t.up p) t.b.reverse (by omega : i ≤ d+(R-d-e))).trans (t.upP p l)

def wrap : Fill f R where
  toTrail := t.wrapTrail p
  start := (t.keepA p t.a.len).trans t.startA
  finish := by
    have := t.b.len
    rw [t.keepB p (by omega),sub_self,t.startB]
  inside i l u := by
    by_cases a : i ≤ d
    · rw [t.keepA p a]
      exact t.inA _ l a
    by_cases b : R-e ≤ i
    · rw [t.keepB p b]
      exact t.inB _ (by omega) (by omega)
    rw [t.keepP p (by omega) (by omega)]
    exact t.room _ (p.inside _ (by omega) (by omega))

end Tile
end SquareFold.Drawing
