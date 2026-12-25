module

public import HP3D.StripLookup

/-! Issue one binary request on actual gaps. A certified transition from it is valid regardless of the assignment of positive lengths in either row. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section
namespace Detour.Library

structure Call where
  i : ℕ
  inside : Flags
  exit : Flags
  u : ℕ
  v : ℕ
  offered : available i inside u
  leaves : exit ≠ []

namespace Call

def panel (c : Call) := (entry c.i).panel
def word (c : Call) := c.inside ++ c.exit
def amount (c : Call) := c.panel.meter+c.u+c.v

def Next (c d : Call) :=
  c.panel.legal d.panel c.exit ∧
    c.v ≤ c.panel.across d.panel + c.panel.toll d.panel c.exit

def head (c : Call) (w : Gaps) := w.take c.inside.length
def tail (c : Call) (w : Gaps) := w.drop c.inside.length

variable {c d : Call} {w t : Gaps}

theorem pieces (h : flags w=c.word) :
    flags (c.head w)=c.inside ∧ flags (c.tail w)=c.exit := by
  unfold word at h
  constructor
  · simpa [head,flags] using congrArg (List.take c.inside.length) h
  simpa [tail,flags] using congrArg (List.drop c.inside.length) h

theorem tail_pos (h : flags w=c.word) : 0 < (c.tail w).length := by
  have a := c.leaves
  rw [← (pieces h).2] at a
  simpa [flags,List.length_pos_iff] using a

def build (c : Call) (w : Gaps) (h : flags w=c.word) :=
  issue c.panel (entry c.i).count (c.head w) (c.tail w) c.u c.v (tail_pos h)
    (realize (i:=c.i) (by rw [(pieces h).1]; exact c.offered))

theorem full (h : flags w=c.word) : (c.build w h).word=w :=
  List.take_append_drop _ _

theorem earns (h : flags w=c.word) : (c.build w h).amount=2*c.amount := by
  change 2*(c.panel.meter+c.u)+2*c.v=2*(c.panel.meter+c.u+c.v)
  omega

theorem short (h : flags w=c.word) : (c.build w h).n ≤ 3 := by
  have a := (bounds c.i).1
  simp only [Panel.ready,Bool.and_eq_true,decide_eq_true_eq] at a
  exact a.1.1.2

theorem turns (h : flags w=c.word) : (c.build w h).k ≤ 5875 :=
  Nat.mul_le_mul_left 125 (bounds c.i).2.2.1

theorem Next.build (s : c.Next d) (h : flags w=c.word) (g : flags t=d.word) :
    (c.build w h).Next (d.build t g) := by
  change c.panel.Connect d.panel (c.tail w) c.v
  apply passage (i:=c.i) (j:=d.i)
  · rw [(pieces h).2]; exact s.1
  rw [(pieces h).2]; exact s.2

end Call
end Detour.Library
end

end HP3D.Profile.Runs.Strip
