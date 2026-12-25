module

public import SquareFold.CutColumns

/-! The two template families of the fan search each have at most
four vertical columns. This is independent of their lengths. -/
@[expose] public section
namespace SquareFold.Sweep
open SquareHP Fan

private theorem four_le (a b c d : ℤ) : ({a,b,c,d} : Finset ℤ).card ≤ 4 := by
  apply (Finset.card_insert_le _ _).trans
  apply Nat.succ_le_succ
  apply (Finset.card_insert_le _ _).trans
  apply Nat.succ_le_succ
  exact (Finset.card_insert_le _ _).trans (by simp)

variable {u v x z : ℤ}

set_option maxHeartbeats 1500000 in
theorem turn_cols (a : 1 ≤ u) (b : 1 ≤ v) (c : 0 ≤ x) (d : x ≤ 1)
    (i : ℤ) (ne : (turn u v x i).2 ≠ (turn u v x (i+1)).2) :
    (turn u v x i).1 ∈ ({0,1,v+x,x} : Finset ℤ) := by
  unfold turn at ne ⊢
  simp only [Finset.mem_insert,Finset.mem_singleton]
  split_ifs at ne ⊢ <;> simp at ne ⊢ <;> omega

set_option maxHeartbeats 1500000 in
theorem triple_cols (u v : ℤ) (c : 1 ≤ z)
    (i : ℤ) (ne : (triple u v z i).2 ≠ (triple u v z (i+1)).2) :
    (triple u v z i).1 ∈ ({0,1,v,-1} : Finset ℤ) := by
  unfold triple at ne ⊢
  simp only [Finset.mem_insert,Finset.mem_singleton]
  split_ifs at ne ⊢ <;> simp at ne ⊢ <;> omega

theorem draw_thin (w : Word) (rev : Bool) (o : ℤ) (a : 1 ≤ u) (b : 1 ≤ v)
    (c : 0 ≤ x) (d : x ≤ 1) : Thin (draw w rev o a b c d).pos 8 := by
  apply thin_of_columns (K := 4)
  intro y
  refine ⟨_,four_le 0 1 (v+x) x,?_⟩
  intro i j e h
  obtain ⟨eq,_,ne⟩ := h.step ((draw w rev o a b c d).step i j e)
  cases rev
  · simp only [draw,Bool.false_eq_true,ite_false] at ne ⊢
    rw [show (j.val:ℤ)-o=i.val-o+1 by omega] at ne
    exact turn_cols a b c d _ ne
  rw [eq]
  simp only [draw,ite_true] at ne ⊢
  rw [show o-(i.val:ℤ)=o-j.val+1 by omega] at ne
  exact turn_cols a b c d _ ne.symm

theorem start_thin (w : Word) (a : 1 ≤ u) (b : 1 ≤ v) (c : 1 ≤ z) :
    Thin (atStart w a b c).pos 8 := by
  apply thin_of_columns (K := 4)
  intro y
  refine ⟨_,four_le 0 1 v (-1),?_⟩
  intro i j e h
  have ne := (h.step ((atStart w a b c).step i j e)).2.2
  simp only [atStart] at ne ⊢
  rw [show (j.val:ℤ) = i.val+1 by omega] at ne
  exact triple_cols u v c _ ne

theorem fan_thin (w : Word) : Thin (Fan.search w).pos 8 := by
  apply Thin.sweep
  intro o
  apply Thin.sweep
  intro i
  apply Thin.sweep
  intro j
  unfold candidates
  exact (start_thin _ _ _ _).better
    (((draw_thin _ _ _ _ _ _ _).better (draw_thin _ _ _ _ _ _ _)).better
      ((draw_thin _ _ _ _ _ _ _).better (draw_thin _ _ _ _ _ _ _)))

theorem tiny_thin (w : Word) (h : lo w ≤ 2) :
    ∃ q, legal w q ∧ Thin q 8 ∧ 69*optimum w ≤ 200*contacts w q := by
  refine ⟨_,walk_ok (Fan.search w),fan_thin w,?_⟩
  rw [contacts_score]
  have := guarantee_optimum w h
  omega

/-- The unrestricted input and output specification with a guarantee on a stated range. -/
def Within (P : Word → Prop) :=
  ∃ algorithm : Word → CubicHP.BinarySource.Candidate,
    CubicHP.Machine.Poly input CubicHP.Machine.binary algorithm ∧
    ∀ w, ∃ f : Fold w, Binary.decode w (algorithm w) = some f ∧ legal w f.pos ∧
      (P w → (69*optimum w+199)/200 ≤ contacts w f.pos)

theorem within {P : Word → Prop} {K : ℕ} (h : ∀ w, P w →
    ∃ q, legal w q ∧ Thin q K ∧ 69*optimum w ≤ 200*contacts w q) : Within P := by
  obtain ⟨alg,time,a⟩ := Time.thin_optimizer K
  refine ⟨alg,time,fun w => ?_⟩
  obtain ⟨f,e,l,d⟩ := a w
  refine ⟨f,e,l,fun p => ?_⟩
  obtain ⟨q,g,t,b⟩ := h w p
  have := d q g t
  omega

theorem fan_machine : Within (fun w => lo w ≤ 2) := within tiny_thin

end SquareFold.Sweep
