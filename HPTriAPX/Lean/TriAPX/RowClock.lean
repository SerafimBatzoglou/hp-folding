module
public import TriAPX.SkipLength

/-! Read every shortened row left to right. The Y contact starts
the clock and the X contact stops it, in either backbone order. -/
@[expose] public section
namespace TriAPX
open Finset
variable {w : Word} {f : Fold w} {P : ContactPair f} {D : RoofData f}
  {E R : ℤ}

namespace Chord
variable (C : Chord P) (K : Skips f C.lo C.hi)

theorem endpoints :
    (C.y.1 = C.lo ∧ C.x.2 = C.hi) ∨ (C.y.1 = C.hi ∧ C.x.2 = C.lo) := by
  rcases le_total C.x.2 C.y.1 with l|r
  · exact .inr ⟨(max_eq_right l).symm,(min_eq_left l).symm⟩
  exact .inl ⟨(min_eq_right r).symm,(max_eq_left r).symm⟩

theorem retained : C.y.1 ∈ K.keep ∧ C.x.2 ∈ K.keep := by
  have a := K.left_end C.inside.2.1
  have b := K.right_end C.inside.2.1
  rcases C.endpoints with ⟨u,v⟩|⟨u,v⟩ <;> rw [u,v] <;> exact ⟨by assumption,by assumption⟩

def clock (i : Idx w) := K.elapsed C.y.1 i

theorem zero : C.clock K C.y.1 = 0 := by simp [clock,Skips.elapsed]

theorem times {i : Idx w} (h : i ∈ K.keep) :
    0 ≤ C.clock K i ∧ C.clock K i ≤ C.clock K C.x.2 := K.between C.endpoints h

theorem cost {i : Idx w} (h : i ∈ K.keep) :
    C.clock K i + K.saving (min C.y.1 i) (max C.y.1 i) =
      |(i.val : ℤ)-C.y.1.val| :=
  K.duration (C.retained K).1 h

theorem speed {i j : Idx w} (hi : i ∈ K.keep) (hj : j ∈ K.keep) :
    gauge (f.pos j-f.pos i) ≤ |C.clock K j-C.clock K i| :=
  K.speed (C.endpoints.imp And.left And.left) hi hj

end Chord

namespace RoofData
variable (D : RoofData f) (C : Chord D.pair) (K : Skips f C.lo C.hi)
def observe (E R : ℤ) (i : Idx w) : Tick := ⟨C.clock K i,D.locate E R i⟩

def readings (E R : ℤ) := K.keep.image (D.observe C K E R)

theorem include_time {i : Idx w} (h : i ∈ K.keep) :
    D.observe C K E R i ∈ D.readings C K E R := mem_image_of_mem _ h

theorem speed (reg : D.cycle.Registered D.time E R)
    (x : Tick) (hx : x ∈ D.readings C K E R) (y : Tick) (hy : y ∈ D.readings C K E R) :
    gauge (y.z-x.z) ≤ |y.t-x.t| := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  simp only [observe,locate,reg.metric]
  exact C.speed K hi hj

end RoofData
end TriAPX
