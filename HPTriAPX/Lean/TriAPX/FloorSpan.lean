module
public import TriAPX.WallChord

/-! A bound on the length of the floor relative to nominal targets
controls descent and horizontal overshoot, in either word order. -/
@[expose] public section
namespace TriAPX
open Finset

theorem floor_excess {x y H : ℤ} {z : Site}
    (len : gauge (z-(y,0)) + gauge ((x,0)-z) ≤ x-y+H) :
    -H ≤ z.2 ∧ 2*y-H ≤ 2*z.1 ∧ 2*z.1 ≤ 2*x+H := by
  have l := gauge_le.mp (le_refl (gauge (z-(y,0))))
  have r := gauge_le.mp (le_refl (gauge ((x,0)-z)))
  simp only [Prod.fst_sub,Prod.snd_sub] at l r
  omega

theorem floor_margin {x y H R : ℤ} {z : Site}
    (hx : target R x) (hy : target R y) (room : 5000*H ≤ R)
    (len : gauge (z-(y,0)) + gauge ((x,0)-z) ≤ x-y+H) :
    -H ≤ z.2 ∧ inStrip R z.1 := by
  obtain ⟨l,a,b⟩ := floor_excess len
  refine ⟨l,?_⟩
  simp only [target,inStrip,abs_eq_max_neg] at hx hy ⊢
  omega

variable {w : Word} {f : Fold w} {P : ContactPair f} {D : RoofData f} {E R : ℤ}

theorem Fold.either_distance (f : Fold w) (i j : Idx w) :
    gauge (f.pos i-f.pos j) ≤ |(i.val : ℤ)-j.val| := by
  rw [abs_eq_max_neg]
  rcases le_total i.val j.val with m|m
  · rw [gauge_flip]
    have := f.distance (i := i) (j := j) m
    omega
  exact (f.distance m).trans (le_max_left _ _)

def Chord.duration (C : Chord P) := |(C.x.2.val : ℤ)-C.y.1.val|

theorem Chord.through (C : Chord P) {i : Idx w} (h : i ∈ Icc C.lo C.hi) :
    gauge (f.pos i-f.pos C.y.1) + gauge (f.pos C.x.2-f.pos i) ≤ C.duration := by
  apply (add_le_add (f.either_distance i C.y.1) (f.either_distance C.x.2 i)).trans
  simp only [lo,hi,mem_Icc,min_le_iff,le_max_iff,Fin.le_def] at h
  simp only [duration,abs_eq_max_neg]
  omega

theorem RoofData.through (C : Chord D.pair) (reg : D.cycle.Registered D.time E R)
    {i : Idx w} (h : i ∈ Icc C.lo C.hi) :
    gauge (D.locate E R i - D.locate E R C.y.1) +
    gauge (D.locate E R C.x.2 - D.locate E R i) ≤ C.duration := by
  unfold locate
  rw [reg.metric,reg.metric]
  exact C.through h

namespace Placed
variable {C : Chord D.pair} {x y d : ℤ} (p : Placed D C E R x y)
    (scale : Scale E R d) (lower : D.pair.onReturn D.patch.2)
    (reg : D.cycle.Registered D.time E R)
include p scale lower reg

theorem endpoints :
    gauge (D.locate E R C.x.2 - (x,0)) ≤ 10*E ∧
    gauge (D.locate E R C.y.1 - (y,0)) ≤ 10*E := by
  have a := ((f.mem_contacts (i := C.x.1) (j := C.x.2)).mp C.hx).2.2.1
  have b := ((f.mem_contacts (i := C.y.1) (j := C.y.2)).mp C.hy).2.2.1
  have := D.mate_location scale lower reg p.right p.front a
  have := D.mate_location scale lower reg p.left p.rear b.symm
  omega

theorem span {H : ℤ} (cost : C.duration ≤ x-y+H)
    {i : Idx w} (h : i ∈ Icc C.lo C.hi) :
    gauge (D.locate E R i-(y,0)) + gauge ((x,0)-D.locate E R i) ≤ x-y+(H+20*E) := by
  obtain ⟨u,v⟩ := p.endpoints scale lower reg
  rw [gauge_flip] at u
  have := RoofData.through C reg h
  have := gauge_triangle (D.locate E R i) (D.locate E R C.y.1) (y,0)
  have := gauge_triangle (x,0) (D.locate E R C.x.2) (D.locate E R i)
  omega

end Placed
end TriAPX
