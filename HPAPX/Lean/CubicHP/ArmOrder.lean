module

public import CubicHP.Wing

/-! Ranking in decreasing y keeps every ray short enough to miss
    every other arm's transverse part at the same end. -/
@[expose] public section
namespace CubicHP.Build

namespace Arm
variable {a b : Arm} {c d : Cell}

theorem opposite (v : a.Valid) (w : b.Valid) (s : a.right ≠ b.right)
    (h : c ∈ a.path) (k : d ∈ b.path) : c.2 ≠ d.2 := by
  obtain ⟨i,hi,e⟩ := v.side h
  obtain ⟨j,hj,f⟩ := w.side k
  intro eq
  rw [eq,f] at e
  cases ha : a.right <;> cases hb : b.right <;>
    simp only [x,ha,hb,Bool.false_eq_true,↓reduceIte] at s e <;> first | contradiction | omega

structure Ordered (a b : Arm) : Prop where
  side : a.right = b.right
  diff : a.rail ≠ b.rail
  level : a.depth ≠ b.depth
  lower : a.rail.1 < b.rail.1 → b.depth < a.depth
  higher : b.rail.1 < a.rail.1 → a.depth < b.depth

theorem Ordered.symm (h : a.Ordered b) : b.Ordered a :=
  ⟨h.side.symm,h.diff.symm,h.level.symm,h.higher,h.lower⟩

theorem Ordered.cancel (o : a.Ordered b) {i j : ℤ} (e : a.x i = b.x j) : i = j := by
  apply b.x_inj
  simpa only [x,o.side] using e

theorem Ordered.ray_wing (o : a.Ordered b) (w : b.Valid)
    (h : c ∈ a.ray) (k : d ∈ b.wing) : c.2 ≠ d.2 := by
  obtain ⟨i,_,hi,e⟩ := on_ray h
  obtain ⟨f,y,_⟩ := w.on_wing k
  intro eq
  rw [← eq,e] at y f
  have := o.higher y
  have := o.cancel (show a.x i = b.x b.depth from f)
  omega

theorem Ordered.apart (o : a.Ordered b) (v : a.Valid) (w : b.Valid)
    (h : c ∈ a.path) (k : d ∈ b.path) : c.2 ≠ d.2 := by
  rcases List.mem_append.mp h with u|u <;> rcases List.mem_append.mp k with t|t
  · obtain ⟨_,_,_,e⟩ := on_ray u
    obtain ⟨_,_,_,f⟩ := on_ray t
    rw [e,f]
    exact fun eq => o.diff (congrArg Prod.snd eq)
  · exact o.ray_wing w u t
  · exact (o.symm.ray_wing v t u).symm
  · intro eq
    have h₁ := (v.on_wing u).1
    rw [eq,(w.on_wing t).1] at h₁
    exact o.level (o.cancel h₁.symm)
end Arm

end CubicHP.Build
