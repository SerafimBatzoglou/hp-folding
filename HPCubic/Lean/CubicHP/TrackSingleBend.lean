module

public import CubicHP.TrackLadderPay

/-! At level zero a single H on each raised arm touches across
the two columns. The lower ground corner supplies two further edges. -/
@[expose] public section
namespace CubicHP.Ratio.Single
open Weave

def singleBend (u c d : ℕ) := finish (pair 0 (fun _ => u) (fun _ => c)) c d

structure OneBend (u c d : ℕ) : Prop where
  room : 2 ≤ u
  even : u%2 = 0
  enter : u+3 ≤ c
  odd : c%2 = 1
  leave : c+3 ≤ d
  last : d%2 = 0

namespace OneBend
variable {u c d : ℕ} (v : OneBend u c d)
include v

theorem order : Ordered 0 (fun _ => u) (fun _ => c) :=
  ⟨⟨show 0 < u from Nat.lt_of_lt_of_le (by decide) v.room,fun _ _ => v.even,
    fun _ _ a b => by omega⟩,fun _ _ => v.odd,fun _ _ a b => by omega,
    show u < c by have := v.enter; omega⟩

theorem one : singleBend u c d 1 = (0,0,-1) := by
  have := v.room
  have := v.enter
  have h : u ≤ apex 0 (fun _ => u) (fun _ => c) := v.order.before (le_refl 0)
  have x := v.order.left.atLevel (k := 0) (j := 1) (Nat.zero_le _)
    (by rw [extend,ite_eq_left le_rfl]; omega) (by omega)
  rw [singleBend,finish_left _ (by omega),pair,ite_eq_left (by omega),outward,climb,x,
    climbAt,ite_eq_left]
  · rfl
  simp [atBend,previous,extend]; omega

theorem paid {H : ℕ → Prop} (first : Bool) (a : H 0) (b : H u) (m : H c)
    (r : H (d-1)) (p : first → 4 ≤ u ∧ H 1) :
    Template false false false d H (3+first.toNat) (singleBend u c d) := by
  have := v.room
  have := v.enter
  have := v.leave
  have := v.odd
  have := v.last
  apply v.order.raised.template v.leave (by omega)
  change Wins (singleBend u c d) d H (3+first.toNat)
  have x : singleBend u c d 0 = (0,0,0) := (finish_left _ (Nat.zero_le c)).trans v.order.first
  have y : singleBend u c d u = (0,1,-1) :=
    (finish_left _ (show u ≤ c by omega)).trans (v.order.early (le_refl 0))
  have z : singleBend u c d c = (0,2,-1) := (finish_left _ le_rfl).trans v.order.exit
  have q : singleBend u c d (d-1) = (0,1,0) := by
    rw [singleBend,finish_right _ _ (by omega),show d-1-(c+1) = 2*((d-c-3)/2)+1 by omega,
      hook_corner]
  have i := (Witnesses.empty (singleBend u c d) d H).prepend
    (i := u) (j := d-1) (by omega) (by
      apply hit_intro (by omega) (by omega) b r
      rw [y,q]; decide)
  have j := i.prepend (i := u) (j := c) (by omega) (by
    apply hit_intro (by omega) (by omega) b m
    rw [y,z]; decide)
  have f := j.optional first (i := 1) (j := u) (by omega) (by
    intro l
    obtain ⟨_,g⟩ := p l
    apply hit_intro (by omega) (by omega) g b
    rw [v.one,y]; decide)
  have g := f.prepend (i := 0) (j := d-1) (by omega) (by
    apply hit_intro (by omega) (by omega) a r
    rw [x,q]; decide)
  exact g.wins (by omega)

end OneBend
end CubicHP.Ratio.Single
