module

public import SquareFold.CutPeak
public import SquareFold.DrawingRoot

/-! Monotone inner caps and bounded outer openings. -/
@[expose] public section
namespace SquareFold.Sweep
open SquareHP Rung Drawing Drawing.Opening

variable {f : ℕ} {a R : ℤ} {K : ℕ}

theorem peak_close (f : ℕ) (h : 0 < R) (o : R%2=1) :
    Peak (Drawing.close f h o).path R := by
  by_cases w : f = 6
  · subst f
    change Peak (fun i => rot (arch R i)) R
    refine ⟨R,h.le,le_rfl,?_,by intros; omega⟩
    intro i _ _
    simp only [rot,arch]
    split_ifs <;> dsimp only <;> omega
  by_cases e : f = 7
  · subst f
    change Peak (fun i => reflect (rot (arch R (R-i)))) R
    refine ⟨0,le_rfl,h.le,by intro i l u; omega,?_⟩
    intro i _ _
    simp only [reflect,rot,arch]
    split_ifs <;> dsimp only <;> omega
  simp only [Drawing.close,dite_eq_right w,dite_eq_right e]
  refine ⟨R/2,by omega,by omega,?_,?_⟩
  · intro i _ _
    unfold arch
    split_ifs <;> dsimp only <;> omega
  intro i _ _
  unfold arch
  split_ifs <;> dsimp only <;> omega

theorem Narrow.reverse {p : Trail a} (b : Narrow p.path a K) :
    Narrow p.reverse.path a K := by
  intro y
  obtain ⟨s,t,v⟩ := b y
  refine ⟨s,t,fun i l r c => ?_⟩
  change Cross y (p.path (a-i)) (p.path (a-(i+1))) at c
  change (p.path (a-i)).1 ∈ s
  rw [show a-i=a-(i+1)+1 by omega] at c ⊢
  rw [(c.swap.step (p.step _ (by omega) (by omega))).1.symm]
  exact v _ (by omega) (by omega) c.swap

theorem flip_open {o : Opening f a} {v : valid f} (h : Narrow o.path a K) :
    Narrow (o.flip v).path a K := (Narrow.reverse (p := o.toTrail) h).mirror

theorem single_open (h : 0 < a) (o : a%2=1) : Narrow (single h o).path a 2 := by
  intro y
  refine ⟨{0,1},(Finset.card_insert_le _ _).trans (by simp),?_⟩
  intro i _ _ _
  change (down (arch a i)).1 ∈ _
  unfold arch
  split <;> simp [down]

theorem vertical_open (h : 0 < a) (o : a%2=1) :
    Narrow (vertical h o).path (a+2) 2 := by
  intro y
  refine ⟨{0,1},(Finset.card_insert_le _ _).trans (by simp),?_⟩
  intro i _ r _
  change ((elbow h o).path i).1 ∈ _
  by_cases low : i ≤ a
  · rw [early low]
    unfold arch
    split <;> simp [down]
  rw [late (by omega)]
  simp only [Drawing.hook,Finset.mem_insert,Finset.mem_singleton]
  split <;> dsimp only <;> omega

theorem sideways_open (h : 0 < a) (o : a%2=1) :
    Narrow (sideways h o).path (a+2) 2 := by
  intro y
  refine ⟨{-(a/2),1},(Finset.card_insert_le _ _).trans (by simp),?_⟩
  intro i _ r c
  have ne := (c.step ((sideways h o).step _ (by omega) r)).2.2
  change (clockwise ((elbow h o).path i)).1 ∈ _
  change (clockwise ((elbow h o).path i)).2 ≠ (clockwise ((elbow h o).path (i+1))).2 at ne
  by_cases low : i < a
  · rw [early low.le,early (by omega)] at ne
    rw [early low.le]
    simp only [clockwise,down,arch,Finset.mem_insert,Finset.mem_singleton] at ne ⊢
    split_ifs at ne ⊢ <;> dsimp only at ne ⊢ <;> omega
  rw [late (by omega),late (by omega)] at ne
  rw [late (by omega)]
  simp only [clockwise,Drawing.hook,Finset.mem_insert,Finset.mem_singleton] at ne ⊢
  split_ifs at ne ⊢ <;> dsimp only at ne ⊢ <;> omega

theorem circuit_bound {o : Opening f a} {p : Fill f R} (h : Narrow o.path a 2)
    (b : Peak p.path R) : Narrow (o.circuit p) (R+a) 4 := by
  intro y
  obtain ⟨s,t,v⟩ := b.narrow y
  obtain ⟨r,u,k⟩ := Narrow.reverse (p := o.toTrail) h y
  refine ⟨s ∪ r,(Finset.card_union_le _ _).trans (Nat.add_le_add t u),?_⟩
  intro i l q c
  by_cases e : i < R
  · rw [o.enter p e.le,o.enter p (by omega)] at c
    rw [o.enter p e.le]
    exact Finset.mem_union_left _ (v _ l e c)
  rw [o.exit p (by omega),o.exit p (by omega)] at c
  rw [o.exit p (by omega)]
  apply Finset.mem_union_right
  rw [show R+a-i=a-(i-R) by omega]
  apply k (i-R) (by omega) (by omega)
  rw [show R+a-i=a-(i-R) by omega,show R+a-(i+1)=a-(i-R+1) by omega] at c
  exact c

end SquareFold.Sweep
