module

public import HP3D.Relative

/-! An interior translation is injective and stays in the grid.
The inverse translation proves equality of limiting frequencies. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology
namespace Scene
variable {f : Field} (L : Limit)

def clip (m : ℕ) (f : Field) : Field := fun z => if inside m z then f z else 0

theorem Fixed.clip (h : Fixed f) (m : ℕ) : Fixed (Scene.clip m f) := by
  obtain ⟨c,r,u⟩ := h
  refine ⟨c,r,fun z => ?_⟩
  unfold Scene.clip; split
  · exact u z
  simpa

theorem clipped (m : ℕ) (h : Fixed f) : mean L (clip m f) = mean L f := by
  apply congr L (h.clip m) h
  filter_upwards [far m] with z e
  exact ite_eq_left e

namespace Move
variable (m : Move)

theorem fixed (h : Fixed f) : Fixed (fun z => f (m.go z)) := by
  obtain ⟨c,r,u⟩ := h
  exact ⟨c,r,fun _ => u _⟩

def width := m.radius + m.inverse.radius

set_option maxHeartbeats 800000 in
theorem finite (t : Sample) (h : 6 ≤ t.n) (u : ∀ z, 0 ≤ f z) :
    t.measure (clip m.width (fun z => f (m.go z))) ≤ t.measure f := by
  let I := t.cells.filter fun i => inside m.width (t.scene h t.emptyShifts i)
  let F := fun i => expect fun d => f (t.scene h d i)
  have a {i} (e : i ∈ I) := (mem_filter.mp e).2
  have v : I.image m.here ⊆ t.cells := by
    intro y l
    obtain ⟨i,e,rfl⟩ := mem_image.mp l
    obtain ⟨_,b,_,c⟩ := m.safe (a e)
    apply mem_product.mpr
    change (m.here i).1 + m.inverse.radius < 2*t.n at b
    change (m.here i).2 + (t.span+m.inverse.radius) < t.width at c
    exact ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
  have g : Set.InjOn m.here I := by
    intro i e j b w
    have k : m.inverse.here (m.here i) = i := m.cancel (z:=t.scene h t.emptyShifts i) (a e)
    have z : m.inverse.here (m.here j) = j := m.cancel (z:=t.scene h t.emptyShifts j) (a b)
    rw [w,z] at k; exact k.symm
  have p : (∑ i ∈ I.image m.here, F i) ≤ ∑ i ∈ t.cells, F i := by
    apply sum_le_sum_of_subset_of_nonneg v
    intro i _ _
    let : Nonempty t.Shifts := ⟨t.emptyShifts⟩
    rw [← expect.const (α:=t.Shifts) 0]
    exact expect.mono fun _ => u _
  rw [sum_image g] at p
  rw [t.measure_eq h,t.measure_eq h]
  apply div_le_div_of_nonneg_right _ t.len_pos.le
  apply le_trans _ p
  unfold I
  rw [sum_filter]
  refine le_of_eq (sum_congr rfl fun i _ => ?_)
  by_cases e : inside m.width (t.scene h t.emptyShifts i)
  · have z (d : t.Shifts) : inside m.width (t.scene h d i) := e
    simp only [clip,z,ite_true]
    rfl
  have z (d : t.Shifts) : ¬inside m.width (t.scene h d i) := e
  let : Nonempty t.Shifts := ⟨t.emptyShifts⟩
  simp only [clip,z,ite_false,expect.const]

theorem le (h : Fixed f) (u : ∀ z, 0 ≤ f z) : mean L (fun z => f (m.go z)) ≤ mean L f := by
  rw [← clipped L m.width (m.fixed h)]
  exact le_of_tendsto_of_tendsto (Scene.tends L ((m.fixed h).clip _)) (Scene.tends L h)
    ((tendsto_atTop.mp L.grows 6).mono (fun t l => m.finite t l u))

theorem preserve (h : Fixed f) (u : ∀ z, 0 ≤ f z) :
    mean L (fun z => f (m.go z)) = mean L f := by
  apply le_antisymm (m.le L h u)
  apply le_trans _ (m.inverse.le L (m.fixed h) (fun _ => u _))
  refine le_of_eq (congr L h (m.inverse.fixed (m.fixed h)) ?_)
  filter_upwards [far m.inverse.width] with z e
  have t := m.inverse.cancel e
  rw [inv_inv] at t
  simp only [go,t]

set_option maxHeartbeats 600000 in
theorem prob_shift (p : Scene → Prop) :
    prob L (fun z => p (m.go z)) = prob L p :=
  by
    unfold prob
    exact m.preserve L (f:=flag p) (Fixed.flag p) (fun z => by unfold flag; split <;> norm_num)

end Move
end Scene
end
end HP3D.Profile
