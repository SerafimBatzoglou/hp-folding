module
public import TriAPX.RowClock

/-! Construct the observed row with the timing tolerances of
Section 7. The inequalities use nominal targets and the retained
word indices, independent of all coordinates of the folded row. -/
@[expose] public section
namespace TriAPX
open Finset

structure Journey {w : Word} {f : Fold w} (D : RoofData f) (E R M m : ℤ) where
  C : Chord D.pair
  K : Skips f C.lo C.hi
  x : ℤ
  y : ℤ
  d : ℤ
  T : ℤ
  q : ℤ
  placed : Placed D C E R x y
  scale : Scale E R d
  lower : D.pair.onReturn D.patch.2
  reg : D.cycle.Registered D.time E R
  sizes : FloorScale E R M m T q
  large : 10^6*m ≤ M
  length : 100000*(C.clock K C.x.2 - (x-y) - 2*M + 20*E) ≤ 400001*M

namespace Journey
variable {w : Word} {f : Fold w} {D : RoofData f} {E R M m : ℤ}
    (J : Journey D E R M m)

def atIndex (i : Idx w) := D.observe J.C J.K E R i

theorem registration :
    |(D.locate E R J.C.x.2).1-J.x| ≤ 10*E ∧
    |(D.locate E R J.C.y.1).1-J.y| ≤ 10*E ∧
    -m ≤ 1000*(D.locate E R J.C.y.1).2 := by
  obtain ⟨a,b⟩ := J.placed.endpoints J.scale J.lower J.reg
  have := J.sizes.fine J.scale.minimum
  have := J.sizes.spacing
  simp only [gauge_le,Prod.fst_sub,Prod.snd_sub,abs_le] at a b ⊢
  omega

theorem cap {L : ℤ}
    (h : 100000*(J.C.clock J.K J.C.x.2 - (J.x-J.y) - 2*M + 20*E) ≤ L) :
    100000*(J.C.clock J.K J.C.x.2 -
      ((D.locate E R J.C.x.2).1-(D.locate E R J.C.y.1).1)-2*M) ≤ L := by
  have a := J.registration
  simp only [abs_le] at a
  omega

def row : Transit M m where
  ticks := D.readings J.C J.K E R
  a := J.atIndex J.C.y.1
  b := J.atIndex J.C.x.2
  start := D.include_time J.C J.K (J.C.retained J.K).1
  finish := D.include_time J.C J.K (J.C.retained J.K).2
  zero := J.C.zero J.K
  time _ m := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp m
    exact J.C.times J.K hi
  speed := D.speed J.C J.K J.reg
  scale := ⟨(J.sizes.margin J.scale.minimum).1,J.large⟩
  high := J.registration.2.2
  limit := J.cap J.length

theorem member {i : Idx w} (hi : i ∈ J.K.keep) :
    J.atIndex i ∈ J.row.ticks := D.include_time J.C J.K hi

theorem short (h : 100000*(J.C.clock J.K J.C.x.2 - (J.x-J.y) - 2*M + 20*E) ≤ M) :
    J.row.Short := J.cap h

def due (i : Idx w) (s u : ℤ) :=
  |100000*(J.C.clock J.K i - (s-J.y) - 2*M)-u| + 1000000*E ≤ M

theorem timed {i : Idx w} {s u : ℤ} (h : J.due i s u) :
    J.row.timed (J.atIndex i) s u := by
  have y := J.registration.2.1
  change |100000*(J.C.clock J.K i - (s-(D.locate E R J.C.y.1).1) - 2*M)-u| ≤ M
  rw [due,abs_eq_max_neg] at h
  rw [abs_le] at y ⊢
  omega

end Journey
end TriAPX
