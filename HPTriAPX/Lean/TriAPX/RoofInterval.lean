module
public import TriAPX.FloorSpan

/-! Every roof site between the chosen H letters through the A
edge is registered, even on a detour within a marker. -/
@[expose] public section
namespace TriAPX
open Finset

theorem RoofTime.between {a b t R : ℤ} (ha : RoofTime R a) (hb : RoofTime R b)
    (l : a ≤ t) (r : t ≤ b) : RoofTime R t := by
  simp only [RoofTime,abs_eq_max_neg] at ha hb ⊢
  omega

namespace Placed
variable {w : Word} {f : Fold w} {D : RoofData f} {C : Chord D.pair}
    {E R x y d : ℤ} (p : Placed D C E R x y)
    (scale : Scale E R d) (lower : D.pair.onReturn D.patch.2)
    (reg : D.cycle.Registered D.time E R)
include p scale lower

theorem roof_site {j : Idx w} (h : j ∈ C.walls true) :
    ∃ t, RoofTime R t ∧ D.cycle.atTime ((D.time : ℤ)+t) = f.pos j := by
  have a := p.front
  have b := p.rear
  simp only [RoofData.WallTime,Bool.false_eq_true,ite_true,ite_false] at a b
  have right := p.right.window scale a.2.2
  have left := p.left.window scale b.2.2
  rw [Chord.walls,ite_eq_left rfl] at h
  rcases mem_union.mp h with v|v
  · obtain ⟨l,r⟩ := mem_Icc.mp v
    refine ⟨_,left.between right ?_ ?_,D.pair.to_front lower
      (mem_Icc.mpr ⟨l,r.trans a.2.1.le⟩)⟩
    all_goals
      simp only [Fin.le_def,Fin.lt_def] at a b l r
      unfold ContactPair.across
      omega
  obtain ⟨l,r⟩ := mem_Icc.mp v
  refine ⟨_,left.between right ?_ ?_,D.pair.to_return lower l (r.trans b.2.1)⟩
  all_goals
    simp only [Fin.le_def,Fin.lt_def] at a b l r
    try unfold ContactPair.across
    omega

include reg

theorem roof_bound {j : Idx w} (h : j ∈ C.walls true) :
    |(D.locate E R j).2| < 5*E := by
  obtain ⟨t,win,eq⟩ := p.roof_site scale lower h
  have a := reg.wall t win
  rw [eq] at a
  unfold RoofData.locate
  simp only [gauge,Prod.snd_sub,sub_zero] at a
  omega

theorem floor_bound {H : ℤ} {s : ℕ} (tail : Tailed w s)
    (cost : C.duration ≤ x-y+H) (room : 5000*(H+20*E) ≤ R)
    {j : Idx w} (h : j ∈ Icc C.lo C.hi) :
    -(H+20*E) ≤ (D.locate E R j).2 ∧ (D.locate E R j).2 < 5*E := by
  obtain ⟨bottom,strip⟩ := floor_margin p.right p.left room (p.span scale lower reg cost h)
  refine ⟨bottom,reg.cap _ ?_ strip⟩
  have mid : j ∈ D.pair.middle := by
    rw [ContactPair.middle,min_eq_left C.crossing.le]
    obtain ⟨l,r⟩ := mem_Icc.mp h
    exact mem_Ioo.mpr ⟨lt_of_lt_of_le C.inside.1 l,lt_of_le_of_lt r C.inside.2.2⟩
  exact (mem_sdiff.mp (D.pair.alternating tail C.crossing (mem_image_of_mem _ mid))).1

end Placed
end TriAPX
