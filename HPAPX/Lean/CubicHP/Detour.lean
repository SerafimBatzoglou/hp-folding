module

public import CubicHP.Direct

/-! The forced three-lane detour of four dimers across width two. -/
@[expose] public section
namespace CubicHP.Fold
variable {w : Word} {f : Fold w} {x n z u : Site} {d : ℕ}

theorem Motion.first_two (p : f.Motion x n (d+1) z u) : f.Two (hop x n) (-n) := by
  cases p with
  | pass a _ _ | turn a _ _ _ => exact a

theorem Motion.enter (p : f.Motion x n (d+2) z u) (s : Syntax w)
    (cl : f.Clean 4 x) (start : f.Three x n) :
    f.Paired (hop x n) (hop x n+n) ∧ f.Motion (hop x n+n) n (d+1) z u := by
  cases p with
  | pass _ bond rest => exact ⟨bond,rest⟩
  | turn _ tr _ rest =>
    have bad := rest.first_two
    rw [hop_slide,hop_back,neg_neg] at bad
    exact (bad.not_three (start.shift s cl tr)).elim

theorem Motion.zero_eq (p : f.Motion x n 0 z u) : z = hop x n ∧ u = n := by
  cases p
  exact ⟨rfl,rfl⟩

theorem Motion.last (p : f.Motion x n 1 z n) (hn : n ∈ dirs) :
    z = hop (hop x n+n) n := by
  cases p with
  | pass _ _ rest => exact rest.zero_eq.1
  | turn _ _ _ rest => exact (dir_ne_neg hn rest.zero_eq.2).elim

theorem Motion.last_bond (p : f.Motion x n 1 z n) (hn : n ∈ dirs) :
    f.Paired (hop x n) (hop x n+n) := by
  cases p with
  | pass _ bond _ => exact bond
  | turn _ _ _ rest => exact (dir_ne_neg hn rest.zero_eq.2).elim

theorem Motion.side_bond (p : f.Motion x n 1 z (-n)) (hn : n ∈ dirs) :
    ∃ t, Across n t ∧ z = x+t ∧ f.Paired (hop x n) (hop x n+t) := by
  cases p with
  | pass _ _ rest => exact (dir_ne_neg hn rest.zero_eq.2.symm).elim
  | turn _ side bond rest =>
    exact ⟨_,side,by rw [rest.zero_eq.1,hop_slide,hop_back],bond⟩

/-- From left to right the four dimer faces are hop x n, hop x n+n,
    inner x n, inner x n+n. -/
def inner (x n : Site) := hop (hop x n+n) n

structure Switch (f : Fold w) (x n t v : Site) : Prop where
  enter : f.Paired (hop x n) (hop x n+n)
  turn₁ : f.Paired (inner x n) (inner x n+t)
  turn₂ : f.Paired (hop x n+n+t) (hop x n+n+t+v)
  exit : f.Paired (inner x n+t+v) (inner x n+t+v+n)

theorem Width.two_end (h : f.Width x n 2) :
    f.Three (acrossGate x n 2) (-n) := by
  cases h.ray with
  | double _ tail =>
    cases tail with
    | double _ last =>
      cases last with
      | triple a =>
        simp only [deeper,neg_neg] at a
        exact a

/-- The data path crosses layer one, reflects laterally on the inner
    face of layer two, reflects on the inner face of layer one, then
    exits straight. Records both lateral displacements and the position
    and direction of the intervening word passage. -/
theorem Motion.detour_bonds (p : f.Motion x n 4 z n) (s : Syntax w)
    (cl : f.Clean 4 x) (h : f.Width x n 2) :
    ∃ t v, Across n t ∧ Across n v ∧ t+v ≠ 0 ∧
      f.Motion (hop (hop x n+n) n + t) (-n) 2 z n ∧
      f.Motion (hop x n+n+t+v) n 1 z n ∧
      f.Switch x n t v ∧ z = acrossGate x n 2 + t + v := by
  obtain ⟨first,a⟩ := p.enter s cl h.start
  cases a with
  | pass _ _ b => exact (b.first_two.not_three h.two_end).elim
  | turn d tr dimer₂ b =>
    rename_i t
    have keep := b
    cases b with
    | pass _ _ c =>
      have bad := c.first_two
      rw [hop_slide _ _ t,hop_back,neg_neg] at bad
      have eq : hop (hop x n + n + t + -n) (-n) = x+t := by
        unfold hop
        abel
      rw [eq] at bad
      exact (bad.not_three (h.start.shift s cl tr)).elim
    | turn e tv dimer₃ c =>
      rename_i v
      rw [hop_slide,hop_back,neg_neg] at c
      have tv' := tv.neg
      rw [neg_neg] at tv'
      rw [hop_slide,hop_back] at dimer₃
      have diff : t+v ≠ 0 := by
        intro cancel
        rw [add_assoc _ t v,cancel,add_zero] at dimer₃
        have eq := first.flip.unique dimer₃.flip
        apply tr.opp
        apply neg_injective
        rw [neg_neg]
        have h : n = -t := eq_neg_of_add_eq_zero_left
          (add_left_cancel (a := hop x n) (by rw [← add_assoc,← eq,add_zero]))
        exact h.symm
      have last := c.last_bond h.start.1.unit
      rw [hop_slide,hop_slide] at last
      refine ⟨t,v,tr,tv',diff,keep,c,⟨first,dimer₂,dimer₃,last⟩,?_⟩
      rw [c.last h.start.1.unit]
      unfold acrossGate
      simp only [acrossGate,hop]
      abel

theorem Motion.detour (p : f.Motion x n 4 z n) (s : Syntax w)
    (cl : f.Clean 4 x) (h : f.Width x n 2) :
    ∃ t v, Across n t ∧ Across n v ∧ t+v ≠ 0 ∧
      f.Motion (hop (hop x n+n) n + t) (-n) 2 z n ∧
      f.Motion (hop x n+n+t+v) n 1 z n ∧
      z = acrossGate x n 2 + t + v := by
  obtain ⟨t,v,a,b,d,e,r,_,eq⟩ := p.detour_bonds s cl h
  exact ⟨t,v,a,b,d,e,r,eq⟩

end CubicHP.Fold
