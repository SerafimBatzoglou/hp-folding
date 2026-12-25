module

public import CubicHP.TrackBendTime

/-! Two H's on the returning arm. The deleted marker touches both.
If there is space for an earlier elbow we may earn a third edge. -/
@[expose] public section
namespace CubicHP.Ratio.Single
open Weave

def duo (a b j : ℕ) := if j = 0 then a else b

def doubleArm (x u c w : ℕ) :=
  if u = 2 then bonus 0 c (fun _ => u) (fun _ => w)
  else pair 1 (duo x u) (duo w c)

def doubleBend (x u c w d : ℕ) := finish (doubleArm x u c w) w d

structure TwoBend (u c w d : ℕ) : Prop where
  room : 2 ≤ u
  even : u%2 = 0
  enter : u+3 ≤ c
  odd : c%2 = 1
  gap : c+2 ≤ w
  later : w%2 = 1
  leave : w+3 ≤ d
  last : d%2 = 0

namespace TwoBend
variable {x u c w d : ℕ} (v : TwoBend u c w d)
include v

theorem order (a : 0 < x) (b : x%2 = 0) (l : x < u) :
    Ordered 1 (duo x u) (duo w c) := by
  refine ⟨⟨a,?_,?_⟩,?_,?_,show u < c by have := v.enter; omega⟩
  · intro i _
    unfold duo; split
    · exact b
    exact v.even
  · intro i j m n
    rw [show i = 0 by omega,show j = 1 by omega]
    exact l
  · intro i _
    unfold duo; split
    · exact v.later
    exact v.odd
  intro i j m n
  rw [show i = 0 by omega,show j = 1 by omega]
  exact show c < w by have := v.gap; omega

theorem spare : Spare 0 (fun _ => u) (fun _ => w) c :=
  ⟨⟨⟨show 0 < u by have := v.room; omega,fun _ _ => v.even,fun _ _ a b => by omega⟩,
    fun _ _ => v.later,fun _ _ a b => by omega,
    show u < w by have := v.enter; have := v.gap; omega⟩,v.odd,v.enter,v.gap⟩

theorem paid {H : ℕ → Prop} (flag : Bool) (a : 0 < x) (b : x%2 = 0)
    (l : u ≠ 2 → x < u) (m : H u) (n : H c) (r : H w)
    (p : flag → x+4 ≤ u ∧ H (x+1)) :
    Template false false false d H (2+flag.toNat) (doubleBend x u c w d) := by
  have := v.enter
  have := v.gap
  have := v.later
  have := v.last
  have := v.leave
  unfold doubleBend doubleArm
  split <;> rename_i e
  · have z : flag = false := by cases flag <;> simp_all
    rw [z]
    apply (v.spare.raised e).paid v.leave (by omega)
    let f := bonus 0 c (fun _ => u) (fun _ => w)
    have h : f u = (0,1,-1) := v.spare.early e (le_refl 0)
    have i : f c = (-1,1,-1) := v.spare.extra e
    have j : f w = (0,2,-1) := v.spare.exit
    have g := (Witnesses.empty f w H).prepend (i := u) (j := w) (by omega) (by
      apply hit_intro (by omega) (by omega) m r
      rw [h,j]; decide)
    exact (g.prepend (i := u) (j := c) (by omega) (by
      apply hit_intro (by omega) (by omega) m n
      rw [h,i]; decide)).wins (by decide)
  have q := v.order a b (l e)
  apply q.raised.paid v.leave (show (d-w)%2 = 1 by omega)
  let f := pair 1 (duo x u) (duo w c)
  have h : f u = (-1,2,-1) := q.early (le_refl 1)
  have i : f c = (-1,3,-1) := q.late (le_refl 1)
  have j : f w = (0,2,-1) := q.exit
  have t : f (x+1) = (-1,1,-1) := q.elbow (show 0 < 1 by decide)
  have g := (Witnesses.empty f w H).prepend (i := u) (j := w) (by omega) (by
    apply hit_intro (by omega) (by omega) m r
    rw [h,j]; decide)
  have y := g.prepend (i := u) (j := c) (by omega) (by
    apply hit_intro (by omega) (by omega) m n
    rw [h,i]; decide)
  exact (y.optional flag (i := x+1) (j := u) (by have := v.even; omega) (by
    intro z
    obtain ⟨_,k⟩ := p z
    apply hit_intro (by omega) (by omega) k m
    rw [t,h]; decide)).wins le_rfl

end TwoBend
end CubicHP.Ratio.Single
