module

public import CubicHP.ElasticRows
public import CubicHP.ElasticTime
public import CubicHP.TipBranch

/-! One long-exit selector for both boosted and unit branches. -/
@[expose] public section
namespace CubicHP.Ratio.Elastic
open LocalPlan Weave

/-- The real initial bend, all primaries, then all but the first
secondary of the last group. The terminal time need not carry H. -/
def times (q d x : ℕ) (u v : Clock) (i : ℕ) :=
  if i = 0 then 0
  else if i = 1 then x
  else if i < q+2 then u (i-2)
  else if i < 2*q+4 then v (i-(q+1))
  else d

structure Long (H : ℕ → Prop) (q d x : ℕ) (u v : Clock) : Prop where
  sample : Samples H d q (q+3) u v
  pos : 0 < q
  bend : H x
  odd : x%2 = 1
  late : 3 ≤ x
  room : x+3 ≤ u 0
  exit : v (q+2)+5 ≤ d

variable {H : ℕ → Prop} {q d x : ℕ} {u v : Clock} {gs : List Spec}

theorem Long.stamps (a : Long H q d x u v) (len : gs.length = 2*q+4)
    (g : Fits (times q d x u v) 0 gs) : Stamps H d (times q d x u v) gs := by
  refine ⟨rfl,?_,?_,g⟩
  · rw [len]
    rw [times,ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_right (by omega)]
  intro i l
  rw [len] at l
  unfold times
  split
  · exact a.sample.first
  split
  · exact a.bend
  split
  · exact (a.sample.early _ (by omega)).2.2
  exact (a.sample.late _ (by omega)).2.2

structure Choices where
  near : Route
  far : Route
  small : Route
  smallLong : Route
  large : Route
  largeLong : Route

def one : Choices := ⟨wide10, wide11, wide12, wide13, wide14, wide15⟩
def two : Choices := ⟨wide20, wide21, wide22, wide23, wide24, wide25⟩
def three : Choices := ⟨wide30, wide31, wide32, wide33, wide34, wide35⟩

def pick (c : Choices) (q d x : ℕ) (u v : Clock) : Line :=
  let f := fun r => draw r (times q d x u v)
  if x = 3 then
    if u 0 = x+3 then f c.near else f c.far
  else if v 1 = u (q-1)+3 then
    if d = v (q+2)+5 then f c.small else f c.smallLong
  else if d = v (q+2)+5 then f c.large else f c.largeLong

def longPath (q d x : ℕ) (u v : Clock) : Line :=
  if q = 1 then pick one q d x u v
  else if q = 2 then pick two q d x u v
  else pick three q d x u v

set_option maxHeartbeats 1200000 in
theorem Long.first (a : Long H 1 d x u v) :
    Template false false false d H 4 (pick one 1 d x u v) := by
  have ⟨p,_,_,b,l,f,g⟩ := a
  have par := p.parity
  have sw := p.cross 0 (by decide) 0 (by decide)
  have u0 := (p.early 0 (by decide)).2.1

  have v0 := (p.late 0 (by decide)).2.1
  have v1 := (p.late 1 (by decide)).2.1
  have v2 := (p.late 2 (by decide)).2.1
  have v3 := (p.late 3 (by decide)).2.1
  have t0 := p.right 0 1 (by decide) (by decide)
  have t1 := p.right 1 2 (by decide) (by decide)
  have t2 := p.right 2 3 (by decide) (by decide)
  change v 3 + 5 ≤ d at g
  simp [pick,one]
  split_ifs
  · apply verified wide10_ok
    apply a.stamps rfl
    simp [Fits,slack,times]
    omega
  · apply verified wide11_ok
    apply a.stamps rfl
    simp [Fits,slack,times]
    omega
  · apply verified wide12_ok
    apply a.stamps rfl
    simp [Fits,slack,times]
    omega
  · apply verified wide13_ok
    apply a.stamps rfl
    simp [Fits,slack,times]
    omega
  · apply verified wide14_ok
    apply a.stamps rfl
    simp [Fits,slack,times]
    omega
  · apply verified wide15_ok
    apply a.stamps rfl
    simp [Fits,slack,times]
    omega

set_option maxHeartbeats 1200000 in
theorem Long.second (a : Long H 2 d x u v) :
    Template false false false d H 6 (pick two 2 d x u v) := by
  have ⟨p,_,_,b,l,f,g⟩ := a
  have par := p.parity
  have sw := p.cross 1 (by decide) 0 (by decide)
  have u0 := (p.early 0 (by decide)).2.1
  have u1 := (p.early 1 (by decide)).2.1
  have e0 := p.left 0 1 (by decide) (by decide)
  have v0 := (p.late 0 (by decide)).2.1
  have v1 := (p.late 1 (by decide)).2.1
  have v2 := (p.late 2 (by decide)).2.1
  have v3 := (p.late 3 (by decide)).2.1
  have v4 := (p.late 4 (by decide)).2.1
  have t0 := p.right 0 1 (by decide) (by decide)
  have t1 := p.right 1 2 (by decide) (by decide)
  have t2 := p.right 2 3 (by decide) (by decide)
  have t3 := p.right 3 4 (by decide) (by decide)
  change v 4 + 5 ≤ d at g
  simp [pick,two]
  split_ifs
  · apply verified wide20_ok
    apply a.stamps rfl
    simp [Fits,slack,times]
    omega
  · apply verified wide21_ok
    apply a.stamps rfl
    simp [Fits,slack,times]
    omega
  · apply verified wide22_ok
    apply a.stamps rfl
    simp [Fits,slack,times]
    omega
  · apply verified wide23_ok
    apply a.stamps rfl
    simp [Fits,slack,times]
    omega
  · apply verified wide24_ok
    apply a.stamps rfl
    simp [Fits,slack,times]
    omega
  · apply verified wide25_ok
    apply a.stamps rfl
    simp [Fits,slack,times]
    omega

set_option maxHeartbeats 1200000 in
theorem Long.third (a : Long H 3 d x u v) :
    Template false false false d H 8 (pick three 3 d x u v) := by
  have ⟨p,_,_,b,l,f,g⟩ := a
  have par := p.parity
  have sw := p.cross 2 (by decide) 0 (by decide)
  have u0 := (p.early 0 (by decide)).2.1
  have u1 := (p.early 1 (by decide)).2.1
  have u2 := (p.early 2 (by decide)).2.1
  have e0 := p.left 0 1 (by decide) (by decide)
  have e1 := p.left 1 2 (by decide) (by decide)
  have v0 := (p.late 0 (by decide)).2.1
  have v1 := (p.late 1 (by decide)).2.1
  have v2 := (p.late 2 (by decide)).2.1
  have v3 := (p.late 3 (by decide)).2.1
  have v4 := (p.late 4 (by decide)).2.1
  have v5 := (p.late 5 (by decide)).2.1
  have t0 := p.right 0 1 (by decide) (by decide)
  have t1 := p.right 1 2 (by decide) (by decide)
  have t2 := p.right 2 3 (by decide) (by decide)
  have t3 := p.right 3 4 (by decide) (by decide)
  have t4 := p.right 4 5 (by decide) (by decide)
  change v 5 + 5 ≤ d at g
  simp [pick,three]
  split_ifs
  · apply verified wide30_ok
    apply a.stamps rfl
    simp [Fits,slack,times]
    omega
  · apply verified wide31_ok
    apply a.stamps rfl
    simp [Fits,slack,times]
    omega
  · apply verified wide32_ok
    apply a.stamps rfl
    simp [Fits,slack,times]
    omega
  · apply verified wide33_ok
    apply a.stamps rfl
    simp [Fits,slack,times]
    omega
  · apply verified wide34_ok
    apply a.stamps rfl
    simp [Fits,slack,times]
    omega
  · apply verified wide35_ok
    apply a.stamps rfl
    simp [Fits,slack,times]
    omega

theorem long_ok (a : Long H q d x u v) (b : q ≤ 3) :
    Template false false false d H (2*q+2) (longPath q d x u v) := by
  have := a.pos
  rcases (by omega : q = 1 ∨ q = 2 ∨ q = 3) with rfl | rfl | rfl
  · exact a.first
  · exact a.second
  exact a.third

end CubicHP.Ratio.Elastic
