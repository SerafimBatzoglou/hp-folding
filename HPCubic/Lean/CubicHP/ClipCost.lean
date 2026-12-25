module

public import CubicHP.ClipMap

/-! Price the clipping algorithm. Each broken join gets charged
once. We also silence rank zero of the first block, which could
otherwise start with a branch if the leading blocks disappeared. -/
@[expose] public section
namespace CubicHP.Ratio.Arm.Clip
noncomputable section
open scoped Classical

variable {xs : Tags} {l i : ℕ}

theorem Safe.breaks (a : Safe xs l) :
    tally (broken xs l) (2*l) ≤ surplus xs l + 1 := by
  have step (k : ℕ) (h : k ≤ 2*l) :
      tally (broken xs l) k + k ≤ src xs l k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have y := ih (by omega)
      have z : src xs l k < src xs l (k+1) := by
        rcases h.eq_or_lt with e|e
        · have t : src xs l (k+1) = blocks xs :=
            tally.locate_end (by rw [a.retained,e])
          rw [t]
          exact (a.spec (by omega)).1
        exact a.strict (by omega) e
      rw [tally.step]
      split
      · rename_i g; have := g.2; omega
      omega
  have h := step _ le_rfl
  have t : src xs l (2*l) = blocks xs := tally.locate_end a.retained.le
  unfold surplus
  omega

def charge (xs : Tags) (l i : ℕ) :=
  (if i = 0 then 8 else 0) + (if i = 4*l then 8 else 0) +
  (if i = 4*l+1 then 8 else 0) + (if i+1 = 4*l then 8 else 0) +
  (if i+1 = 8*l then 8 else 0) +
  (if i%4 = 3 ∧ broken xs l (i/4) then 8 else 0)

theorem Safe.rank_cost (a : Safe xs l) (h : i < 8*l) :
    (read xs (old xs l i)).net ≤ (read (clip xs l) i).net + charge xs l i := by
  rw [at_rank xs h,remap]
  split
  · rename_i s
    have f : i%4 ≠ 2 := by unfold silent at s; omega
    have w := small_net (i := old xs l i) a.ready (by rw [period]; exact f)
    unfold charge
    unfold silent at s
    split_ifs <;> first | omega | tauto
  omega

theorem broken_count (xs : Tags) (l : ℕ) :
    (∑ i ∈ Finset.range (8*l), if i%4 = 3 ∧ broken xs l (i/4) then 8 else 0) =
      8*tally (broken xs l) (2*l) := by
  have eq (k : ℕ) :
      (∑ i ∈ Finset.range (4*k), if i%4 = 3 ∧ broken xs l (i/4) then 8 else 0) =
      8*tally (broken xs l) k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ]
      simp only [Finset.sum_range_succ]
      rw [ih,tally.step]
      simp only [show 4*k%4 = 0 by omega,show (4*k+1)%4 = 1 by omega,
        show (4*k+2)%4 = 2 by omega,show (4*k+3)%4 = 3 by omega,
        show (4*k+3)/4 = k by omega]
      by_cases m : broken xs l k <;> simp [m,Nat.mul_add]
  rw [show 8*l = 4*(2*l) by omega]
  exact eq _

theorem Safe.charge_limit (a : Safe xs l) :
    ∑ i ∈ Finset.range (8*l), charge xs l i ≤ 8*(surplus xs l+6) := by
  have unique (p : ℕ → Prop) [DecidablePred p] (single : ∀ i j, p i → p j → i=j) :
      (∑ i ∈ Finset.range (8*l), if p i then 8 else 0) ≤ 8 := by
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul]
    have : ((Finset.range (8*l)).filter p).card ≤ 1 :=
      Finset.card_le_one.mpr (fun i hi j hj =>
        single i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
    exact Nat.mul_le_mul_right 8 this
  have := unique (fun i => i=0) (by intros; omega)
  have := unique (fun i => i=4*l) (by intros; omega)
  have := unique (fun i => i=4*l+1) (by intros; omega)
  have := unique (fun i => i+1=4*l) (by intros; omega)
  have := unique (fun i => i+1=8*l) (by intros; omega)
  have := a.breaks
  simp only [charge,Finset.sum_add_distrib,broken_count]
  omega

theorem group_old (xs : Tags) (l : ℕ) :
    ∑ i ∈ Finset.range (2*l), worth xs (src xs l i) =
    ∑ j ∈ Finset.range (8*l), (read xs (old xs l j)).net := by
  have eq (n : ℕ) :
      ∑ i ∈ Finset.range n, worth xs (src xs l i) =
      ∑ j ∈ Finset.range (4*n), (read xs (old xs l j)).net := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,ih,Nat.mul_succ]
      simp only [Finset.sum_range_succ]
      have e (k : ℕ) (h : k < 4) : old xs l (4*n+k) = 4*src xs l n + k := by
        unfold old
        rw [show (4*n+k)/4 = n by omega,show (4*n+k)%4 = k by omega]
      have base : old xs l (4*n) = 4*src xs l n := e 0 (by decide)
      simp only [worth,four,base,e 1 (by decide),e 2 (by decide),e 3 (by decide),Nat.add_assoc]
  rw [show 8*l = 4*(2*l) by omega]
  exact eq _

theorem Safe.price (a : Safe xs l) :
    total Tag.net xs ≤ total Tag.net (clip xs l) + 30*surplus xs l + 320 := by
  have c := a.selection
  rw [group_old] at c
  have b := Finset.sum_le_sum (s := Finset.range (8*l)) (fun _ hi => a.rank_cost (Finset.mem_range.mp hi))
  rw [Finset.sum_add_distrib] at b
  have h := total_sum (clip xs l) Tag.net
  rw [size] at h
  have := tail a.ready
  have := a.charge_limit
  omega

theorem together {ys : Tags} (a : Safe xs l) (b : Safe ys l)
    (d : blocks xs + blocks ys ≤ 4*l+36) :
    total Tag.net xs + total Tag.net ys ≤
      Shift.earned (8*l) (clip xs l) (clip ys l) +
      Shift.earned (8*l) (clip ys l) (clip xs l) + 1660 := by
  have x := a.price
  have y := b.price
  have := a.room
  have := b.room
  have := Shift.paid a.clipped b.clipped
  unfold surplus at x y
  omega

end
end CubicHP.Ratio.Arm.Clip
