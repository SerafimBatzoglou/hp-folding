module

public import CubicHP.TrackRibbon

/-! The terminal point is the only site on the far boundary.
All earlier sites have disjoint boxes between different edges. -/
@[expose] public section
namespace CubicHP.Ratio.Slide.Ribbon
open Weave Elastic

structure Good (k : ℕ) (l : Trace) : Prop where
  run : Weave.Run (paint k l) (Elastic.width l)
  inside : ∀ i < Elastic.width l, Board.Slab k false (paint k l i)
  cover : ∀ i < Elastic.width l, ∃ b ∈ region (shape l), b.Has (paint k l i)

variable {k : ℕ} {l : Trace}

theorem good (ok : legal k (shape l)) (r : Ready l) : Good k l := by
  induction l with
  | nil =>
    refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> simp [Elastic.width]
  | cons z l ih =>
    obtain ⟨e,h⟩ := z
    simp only [shape_cons,legal,edgeOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
    obtain ⟨⟨⟨⟨a,p⟩,c⟩,b⟩,v⟩ := ok
    have t := ih v (fun _ _ u => r _ _ (List.mem_cons_of_mem _ u))
    have fix := r e h (List.mem_cons_self ..)
    have left := arc_run a p fix
    have zone (i : ℕ) (hi : i < 2*h+1) : Board.Slab k false (e.draw h i) := by
      obtain ⟨A,ha,pa⟩ := e.contained h hi fix
      obtain ⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩ := b A ha
      unfold Box.Has at pa
      exact ⟨by omega,by omega,by omega,.inl (by omega)⟩
    have dis : ∀ i < 2*h+1, ∀ j ≤ Elastic.width l, e.draw h i ≠ paint k l j := by
      intro i hi j hj
      rcases hj.eq_or_lt with rfl|u
      · rw [last]
        intro g
        have y := (zone i hi).high
        rw [g] at y
        simp [Board.diag,X,Y] at y
        omega
      obtain ⟨A,ha,pa⟩ := e.contained h hi fix
      obtain ⟨B,hb,pb⟩ := t.cover j u
      exact Box.ne ((b A ha).2 B hb) pa pb
    constructor
    · constructor
      · intro i hi j hj eq
        rw [Elastic.width] at hi hj
        simp only [paint] at eq
        split_ifs at eq with x y y
        · exact left.simple _ x.le _ y.le eq
        · exact False.elim (dis i x _ (by omega) eq)
        · exact False.elim (dis j y _ (by omega) eq.symm)
        have := t.run.simple _ (by omega) _ (by omega) eq
        omega
      intro i hi
      rw [Elastic.width] at hi
      by_cases x : i < 2*h+1
      · rw [head c x.le,head c x]
        exact left.step i x
      rw [tail _ _ _ _ (by omega),tail _ _ _ _ (by omega),
        show i+1-(2*h+1) = i-(2*h+1)+1 by omega]
      exact t.run.step _ (by omega)
    · intro i hi
      rw [Elastic.width] at hi
      simp only [paint]
      split
      · exact zone i (by omega)
      exact t.inside _ (by omega)
    intro i hi
    rw [Elastic.width] at hi
    simp only [paint,shape_cons,region,List.flatMap_cons]
    split
    · obtain ⟨A,u,s⟩ := e.contained h (show i < _ by omega) fix
      exact ⟨A,List.mem_append_left _ u,s⟩
    obtain ⟨A,u,s⟩ := t.cover (i-(2*h+1)) (by omega)
    exact ⟨A,List.mem_append_right _ u,s⟩

end CubicHP.Ratio.Slide.Ribbon
