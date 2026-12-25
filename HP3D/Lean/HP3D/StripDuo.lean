module

public import HP3D.StripCall

/-! Group two successive binary requests, joining at the outer edge and returning to zero. This is the unit at which a paid list may be cut. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section
namespace Detour.Library

structure Duo where
  a : Call
  b : Call
  join : a.Next b
  left : a.panel.x = 0
  right : b.panel.y = 0

namespace Duo

def Next (p q : Duo) := p.b.Next q.a
def word (p : Duo) := p.a.word ++ p.b.word
def amount (p : Duo) := 2*(p.a.amount+p.b.amount)
def first (p : Duo) (w : Gaps) := w.take p.a.word.length
def last (p : Duo) (w : Gaps) := w.drop p.a.word.length

variable {p q : Duo} {w t : Gaps} {D : ℕ}

theorem pieces (h : flags w=p.word) :
    flags (p.first w)=p.a.word ∧ flags (p.last w)=p.b.word := by
  unfold word at h
  constructor
  · simpa [first,flags] using congrArg (List.take p.a.word.length) h
  simpa [last,flags] using congrArg (List.drop p.a.word.length) h

def build (p : Duo) (w : Gaps) (h : flags w=p.word) : Move.Pair :=
  Move.pair (p.join.build (pieces h).1 (pieces h).2)
    (by change (p.a.panel.x:ℤ)=0; simp [p.left])
    (by change (p.b.panel.y:ℤ)=0; simp [p.right])
    (Call.short _) (Call.short _)

theorem full (h : flags w=p.word) : (Move.ticket (p.build w h)).word=w := by
  change (Move.attach (p.join.build (pieces h).1 (pieces h).2)).word=w
  rw [Move.word_attach,Call.full,Call.full]
  exact List.take_append_drop _ _

theorem earns (h : flags w=p.word) : (Move.ticket (p.build w h)).amount=p.amount := by
  change (Move.attach (p.join.build (pieces h).1 (pieces h).2)).amount=_
  rw [Move.amount_attach,Call.earns,Call.earns,amount,mul_add]

theorem legal (h : flags w=p.word) (e : p.amount ≤ D) (k : 12018 ≤ D) :
    Move.Legal D (p.build w h) := by
  constructor
  · exact (earns h).le.trans e
  have := Call.turns (pieces h).1
  have := Call.turns (pieces h).2
  change (p.a.build _ (pieces h).1).k + 134 + (p.b.build _ (pieces h).2).k + 134 ≤ D
  omega

theorem Next.build (s : p.Next q) (h : flags w=p.word) (e : flags t=q.word) :
    Move.Follows (p.build w h) (q.build t e) :=
  Move.later (p.join.build _ _) (Move.prior (q.join.build _ _)
    (Call.Next.build s (pieces h).2 (pieces e).1))

end Duo
end Detour.Library
end

end HP3D.Profile.Runs.Strip
