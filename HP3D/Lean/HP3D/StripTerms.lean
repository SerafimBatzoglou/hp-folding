module

public import HP3D.StripRates

/-! A twelve-bit digit declares the three permitted lengths and the three guaranteed restored H payments. Its proof makes no reference to the underlying geometry. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour

def supports (d s : ℕ) :=
  if s=1 then d.testBit 0 else if s=2 then d.testBit 1 else d.testBit 2

def ask (d : ℕ) (front : Bool) (n : ℕ) :=
  if n=0 then d/8%8 else if front then d/64%8 else d/512%8

def honors (T : ℕ) (c : Arc) (d : ℕ) :=
  (!d.testBit 0 || c.direct) &&
  (!d.testBit 1 || (c.q != 0 && pays T c.q (d/8%8))) &&
  (!d.testBit 2 || (c.m != 0 && pays T c.a (d/64%8) && pays T c.b (d/512%8)))

inductive Claim (d : ℕ) : Gaps → ℕ → Prop
  | basic {w : Gaps} {u : ℕ} (p : 0 < w.length) (h : supports d (Lower.span w))
      (r : u ≤ due w) : Claim d w u
  | front {n u : ℕ} (h : supports d (n+2)) (r : u ≤ ask d true n) : Claim d [0,n] u
  | back {n u : ℕ} (h : supports d (n+2)) (r : u ≤ ask d false n) : Claim d [n,0] u

variable {c : Arc} {d T s n u : ℕ} {w : Gaps} {D : Finset Site}

theorem accepts_digit (h : honors T c d) (e : supports d s) : c.accepts s := by
  simp only [honors,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',bne_iff_ne] at h
  unfold supports at e
  unfold Arc.accepts
  split_ifs at e ⊢
  · exact h.1.1.resolve_left (by simp [e])
  · exact decide_eq_true (h.1.2.resolve_left (by simp [e])).1
  exact decide_eq_true (h.2.resolve_left (by simp [e])).1.1

theorem paid_digit (h : honors T c d) (e : supports d (n+2)) (b : Bool) :
    pays T (if n=0 then c.q else if b then c.a else c.b) (ask d b n) := by
  simp only [honors,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
  cases n with
  | zero =>
    have a : d.testBit 1 := e
    exact (h.1.2.resolve_left (by simp [a])).2
  | succ n =>
    have a : d.testBit 2 := by simpa [supports] using e
    have t := h.2.resolve_left (by simp [a])
    cases b
    · exact t.2
    exact t.1.2

theorem Claim.use (g : Covers D T) (h : honors T c d) (e : Claim d w u) :
    c.Use D w u := by
  cases e with
  | basic p f r => exact .basic p (accepts_digit h f) r
  | front f r =>
    apply Arc.Use.front (accepts_digit h f)
    exact r.trans (g.links_at (paid_digit h f true))
  | back f r =>
    apply Arc.Use.back (accepts_digit h f)
    exact r.trans (g.links_at (paid_digit h f false))

end Detour

end HP3D.Profile.Runs.Strip
