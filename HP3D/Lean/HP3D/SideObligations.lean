module

public import HP3D.SideLimit

/-! The only obligations using moved edges are a double vertical credit and a diagonal whose target also has a single partner. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Side
open Way Bond Revision Extension

def secure (z : Scene) := ¬erased (below.inverse.go z) ∧
  (F₁ z → (F₁ (below.go z) → ¬erased (below.go z)) ∧
    (F₁ (slant.go z) → ¬erased (slant.go z)))
def sound (j : Event) := ∀ᶠ z in bulk, j z → secure z

def W (p j : Event) (z : Scene) :=
  Flank.still z.fits (mask p z) (activeSet j z.fits)

variable (p j : Event) (k : Bond)
theorem memW : ∀ᶠ z in bulk, z.i ∈ W p j z ↔ erased z ∧ S z ∧ ¬p z ∧ ¬j z := by
  filter_upwards [saved,interior] with z a e
  constructor
  · intro g
    obtain ⟨x,y⟩ := Finset.mem_sdiff.mp g
    obtain ⟨m,n⟩ := Finset.mem_filter.mp x
    exact ⟨(a.mp m).1,(a.mp m).2,n,fun t => y (Finset.mem_filter.mpr
      ⟨grid_mem.mpr (index_ok e),t⟩)⟩
  rintro ⟨d,s,n,m⟩
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨a.mpr ⟨d,s⟩,n⟩,
    fun t => m (Finset.mem_filter.mp t).2⟩

theorem cap : ∀ᶠ z in bulk, 0 < k.due z → ¬p z → ¬p (k.step.go z) →
    kept p j k z = Fund.capacity (W p j z) z.i (k.step.go z).i := by
  filter_upwards [k.endpoints,lost_iff,k.step.via lost_iff] with z a b d t m n
  have x : z.i ∈ Endcap.remain z.fits (mask p z) := mem_filter.mpr ⟨b.mpr (a t).1,m⟩
  have y : (k.step.go z).i ∈ Endcap.remain z.fits (mask p z) :=
    mem_filter.mpr ⟨d.mpr (a t).2,n⟩
  exact ite_eq_left (And.intro x y)

theorem vertical (v : sound j) : ∀ᶠ z in bulk, 0 < direct.due z →
    ¬p z → ¬p (below.go z) → direct.due z ≤ kept p j direct z := by
  filter_upwards [cap p j direct,memW p j,below.via (memW p j),below_eq,interior,single_only,upper_two,
    direct.endpoints,v,below.via v,below.undo] with z c m n e g t two a u w r d x y
  rw [c d x y]
  have b : 1 + (if z.i ∈ W p j z ∧ (below.go z).i ∈ W p j z then (1:ℝ) else 0) ≤
      Fund.capacity (W p j z) z.i (direct.step.go z).i := by
    simp only [step,Move.go,e]
    exact Fund.straight_bound _ g
  apply le_trans _ b
  by_cases o : 1 < direct.due z
  · obtain ⟨i,l⟩ := t o
    have q : ¬j z := fun s => (u s).2 i |>.1 l (a d).2
    have f : ¬j (below.go z) := fun s => (w s).1 (r.symm ▸ (show erased z from (a d).1))
    have h := m.mpr ⟨(a d).1,(F₁_iff.mp i).2,x,q⟩
    have h' := n.mpr ⟨(a d).2,(F₁_iff.mp l).2,y,f⟩
    change (below.go z).i ∈ W p j z at h'
    rw [ite_eq_left (And.intro h h')]
    linarith only [two]
  split <;> linarith only [le_of_not_gt o]

end Side
end Scene
end
end HP3D.Profile
