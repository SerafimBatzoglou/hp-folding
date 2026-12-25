module

public import CubicHP.Arm

/-! Each arm is simple. Above the common shelf only its private
    crossing coordinate can occur. -/
@[expose] public section
namespace CubicHP.Build

namespace Arm
variable {a : Arm} {c : Cell}

theorem on_ray (m : c ∈ a.ray) :
    ∃ d, a.start < d ∧ d ≤ a.depth ∧ c.2 = (a.x d,a.rail) := segment_mem m

theorem Valid.on_wing (v : a.Valid) (m : c ∈ a.wing) :
    c.2.1 = a.x a.depth ∧ a.rail.1 < c.2.2.1 ∧ (a.shelf < c.2.2.1 → c.2.2.2 = a.z) := by
  have := v.ylow
  simp only [wing,List.mem_append] at m
  rcases m with (m|m)|m
  · obtain ⟨i,h,k,e⟩ := segment_mem m
    rw [e]
    exact ⟨rfl,h,fun j => False.elim (not_lt_of_ge k j)⟩
  · obtain ⟨i,_,_,e⟩ := segment_mem m
    rw [e]
    exact ⟨rfl,this,fun j => False.elim (lt_irrefl _ j)⟩
  · obtain ⟨i,h,_,e⟩ := segment_mem m
    rw [e]
    exact ⟨rfl,lt_trans this (show a.shelf < i from h),fun _ => rfl⟩

theorem Valid.above (v : a.Valid) (m : c ∈ a.path) (y : a.shelf < c.2.2.1) :
    c.2.1 = a.x a.depth ∧ c.2.2.2 = a.z := by
  rcases List.mem_append.mp m with m|m
  · obtain ⟨_,_,_,e⟩ := on_ray m
    rw [e] at y
    exact False.elim (not_lt_of_ge v.ylow.le y)
  · obtain ⟨d,_,z⟩ := v.on_wing m
    exact ⟨d,z y⟩

theorem Valid.side (v : a.Valid) (m : c ∈ a.path) :
    ∃ d, 0 < d ∧ c.2.1 = a.x d := by
  rcases List.mem_append.mp m with m|m
  · obtain ⟨i,h,_,e⟩ := on_ray m
    exact ⟨i,lt_trans v.pos h,congrArg Prod.fst e⟩
  · exact ⟨_,lt_trans v.pos v.room,(v.on_wing m).1⟩

theorem wing_single (a : Arm) : Single a.wing := by
  have r : Single a.rise :=
    segment_single (fun _ _ e => congrArg (fun s : Site => s.2.1) e) _ _
  have t : Single a.turn :=
    segment_single (fun _ _ e => congrArg (fun s : Site => s.2.2) e) _ _
  have b : Single a.boost :=
    segment_single (fun _ _ e => congrArg (fun s : Site => s.2.1) e) _ _
  refine (r.join t ?_).join b ?_
  · intro i hi j hj e
    obtain ⟨_,_,_,u⟩ := segment_mem hi
    obtain ⟨_,_,_,w⟩ := segment_mem hj
    rw [u,w] at e
    simp only [Prod.mk.injEq] at e
    omega
  · intro i hi j hj e
    obtain ⟨_,_,_,w⟩ := segment_mem hj
    rcases List.mem_append.mp hi with h|h <;>
      obtain ⟨_,_,_,u⟩ := segment_mem h <;> rw [u,w] at e <;>
      simp only [Prod.mk.injEq] at e <;> omega

theorem Valid.single (v : a.Valid) : Single a.path := by
  have r : Single a.ray :=
    segment_single (fun _ _ e => a.x_inj (congrArg Prod.fst e)) _ _
  refine r.join a.wing_single ?_
  intro i hi j hj e
  obtain ⟨_,_,_,u⟩ := on_ray hi
  have y := (v.on_wing hj).2.1
  rw [← e,u] at y
  exact lt_irrefl _ y

end Arm

end CubicHP.Build
