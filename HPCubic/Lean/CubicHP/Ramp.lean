module

public import CubicHP.Labels

/-! Each outlet reaches its assigned lane by a single lateral move.
At a meeting of two ramps on one face, either the larger key has
already moved or the smaller key is still at its starting coordinate. -/
@[expose] public section
namespace CubicHP.Ratio.Grid.Outlet

variable {B : ℤ} {x : Cell} (a : Outlet B)

structure Stage (t u : ℤ) : Prop where
  low : B ≤ t
  high : t ≤ outer B
  left : a.u ≤ u
  right : u ≤ a.key
  early : t < a.level → u = a.u
  late : a.level < t → u = a.key

def ramp : Set Cell := {x | ∃ t u, a.Stage t u ∧ x = a.f.atLevel t u a.v}

theorem stage_dom {t u : ℤ} (h : a.Stage t u) : a.f.Dominant (a.f.atLevel t u a.v) := by
  have p := a.lane
  have q := a.tail
  have := a.heights
  obtain ⟨l,_,i,j,k,_⟩ := h
  apply a.f.dominant _ (by omega)
  by_cases e : t < a.level
  · have := k e; omega
  omega

theorem ramp_inside (h : x ∈ a.ramp) : Inside (outer B) x := by
  obtain ⟨t,u,⟨p,q,i,j,_,_⟩,rfl⟩ := h
  have := a.lane
  have := a.tail
  have := a.heights
  exact a.f.level_inside (by omega) (by omega) (by omega)

theorem ramp_start (h : x ∈ a.ramp) (hx : Inside B x) : x = a.tip := by
  obtain ⟨t,u,p,rfl⟩ := h
  have q : t = B := le_antisymm (le_of_not_gt fun g => a.f.outside t u a.v g hx) p.low
  have := a.heights
  rw [p.early (by omega),q]
  rfl

theorem ramp_end (h : x ∈ a.ramp) : x ∈ a.shifted.zone → x = a.shifted.tip :=
  fun e => e.2.2 (a.ramp_inside h)

theorem stages_order {a b : Outlet B} {t u : ℤ} (lt : a.key < b.key)
    (p : a.Stage t u) (q : b.Stage t u) (v : a.v = b.v) : False := by
  have l : b.level < a.level := by unfold level; omega
  by_cases e : b.level < t
  · have := q.late e
    have := p.right
    omega
  have s := p.early (by omega)
  have j := q.left
  have i : a.u ≤ b.u := le_of_not_gt fun h => (not_lt_of_ge lt.le) (order h)
  have r : a.u = b.u := by omega
  unfold key at lt
  rw [r,v] at lt
  exact lt_irrefl _ lt

theorem ramp_unique {a b : Outlet B} (i : x ∈ a.ramp) (j : x ∈ b.ramp) : a = b := by
  obtain ⟨t,u,p,rfl⟩ := i
  obtain ⟨s,w,q,e⟩ := j
  have d := a.stage_dom p
  have g := b.stage_dom q
  rw [← e] at g
  have face := d.unique g
  rw [face] at e
  have et := congrArg b.f.height e
  have eu := congrFun e b.f.b
  have ev := congrFun e b.f.c
  simp only [Face.at_h,Face.at_b,Face.at_c] at et eu ev
  subst s w
  rcases lt_trichotomy a.key b.key with lt|eq|lt
  · exact (stages_order lt p q ev).elim
  · exact identify face eq
  exact (stages_order lt q p ev.symm).elim

theorem ramp_reach : Reach a.ramp a.tip a.shifted.tip := by
  have := a.lane
  have := a.heights
  have p : Reach a.ramp a.tip (a.f.atLevel a.level a.u a.v) :=
    Reach.line (fun t => a.f.atLevel t a.u a.v) (fun _ => a.f.step_level ..) (by omega)
      fun t _ _ => ⟨t,a.u,by constructor <;> intros <;> omega,rfl⟩
  have q : Reach a.ramp (a.f.atLevel a.level a.u a.v) (a.f.atLevel a.level a.key a.v) :=
    Reach.line (fun u => a.f.atLevel a.level u a.v) (fun _ => a.f.step_lane ..) (by omega)
      fun u _ _ => ⟨a.level,u,by constructor <;> intros <;> omega,rfl⟩
  exact (p.trans q).trans (Reach.line (fun t => a.f.atLevel t a.key a.v)
    (fun _ => a.f.step_level ..) (by omega : a.level ≤ outer B)
    fun t _ _ => ⟨t,a.key,by constructor <;> intros <;> omega,rfl⟩)

end CubicHP.Ratio.Grid.Outlet
