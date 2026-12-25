module
public import TriAPX.BatchWord

/-! Exact comparisons for the source ratio. Both optimization
directions use the same ascending sequence of improvement factors. -/
@[expose] public section
namespace TriAPX.Source

inductive Sense
  | maximize
  | minimize

structure Ratio where
  top : ℕ
  bot : ℕ
  pos : 0 < bot
  gt : bot < top

namespace Ratio
variable (r : Ratio)

def steps (R : ℕ) := r.bot*R
theorem many {R : ℕ} (h : 0 < R) : 0 < r.steps R := Nat.mul_pos r.pos h

theorem linear (k : ℕ) : (r.bot+k)*r.bot^k ≤ r.bot*r.top^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = ((r.bot+k)*r.bot^k)*r.bot + r.bot*r.bot^k := by ring
      _ ≤ (r.bot*r.top^k)*r.bot + r.bot*r.top^k :=
        Nat.add_le_add (Nat.mul_le_mul_right _ ih)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left r.gt.le _))
      _ = r.bot*r.top^k*(r.bot+1) := by ring
      _ ≤ r.bot*r.top^k*r.top := Nat.mul_le_mul_left _ r.gt
      _ = _ := by rw [pow_succ,Nat.mul_assoc]

theorem exceeds (R : ℕ) : R*r.bot^(r.steps R) < r.top^(r.steps R) := by
  apply lt_of_mul_lt_mul_left' (a := r.bot)
  have e := Nat.mul_lt_mul_of_pos_right
    (show r.bot*R < r.bot+r.steps R by unfold steps; have := r.pos; omega)
    (Nat.pow_pos r.pos (n := r.steps R))
  rw [mul_assoc] at e
  exact e.trans_le (r.linear _)

def meets (s : Sense) (a y i : ℕ) : Prop :=
  match s with
  | .maximize => a*r.top^i ≤ y*r.bot^i
  | .minimize => y*r.top^i ≤ a*r.bot^i

def within (s : Sense) (y z : ℕ) : Prop :=
  match s with
  | .maximize => z*r.bot ≤ y*r.top
  | .minimize => y*r.bot ≤ z*r.top

def baseline (s : Sense) (R a z : ℕ) : Prop :=
  match s with
  | .maximize => z ≤ a*R
  | .minimize => a ≤ z*R

theorem start (s : Sense) (a : ℕ) : r.meets s a a 0 := by cases s <;> simp [meets]

private theorem back {i a y : ℕ}
    (h : a*r.top^(i+1) ≤ y*r.bot^(i+1)) : a*r.top^i ≤ y*r.bot^i := by
  rw [pow_succ,pow_succ,←mul_assoc,←mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ r.gt.le).trans h) r.pos

theorem earlier {s : Sense} {i j a y : ℕ} (h : r.meets s a y j) (l : i ≤ j) :
    r.meets s a y i := by
  induction j, l using Nat.le_induction with
  | base => exact h
  | succ j _ ih =>
    apply ih
    cases s
    · exact r.back h
    exact r.back h

theorem next {s : Sense} {i a y z : ℕ} (h : r.meets s a y i)
    (bad : ¬ r.within s y z) : r.meets s a z (i+1) := by
  cases s <;> simp only [within,meets,not_le] at *
  · calc
      _ = a*r.top^i*r.top := by rw [pow_succ,mul_assoc]
      _ ≤ y*r.bot^i*r.top := Nat.mul_le_mul_right _ h
      _ = y*r.top*r.bot^i := by ring
      _ ≤ z*r.bot*r.bot^i := Nat.mul_le_mul_right _ bad.le
      _ = _ := by ring
  calc
    _ = z*r.top*r.top^i := by ring
    _ ≤ y*r.bot*r.top^i := Nat.mul_le_mul_right _ bad.le
    _ = y*r.top^i*r.bot := by ring
    _ ≤ a*r.bot^i*r.bot := Nat.mul_le_mul_right _ h
    _ = _ := by ring

end Ratio
end TriAPX.Source

namespace TriAPX.Source.Ratio
variable (r : Ratio) {s : Sense} {R a y z : ℕ}

theorem impossible (pos : 0 < a) (h : baseline s R a z)
    (u : r.meets s a z (r.steps R)) : False := by
  have e := r.exceeds R
  cases s <;> simp only [baseline,meets] at h u
  · have g := Nat.mul_lt_mul_of_pos_left e pos
    rw [←mul_assoc] at g
    exact g.not_ge (u.trans (Nat.mul_le_mul_right _ h))
  have p : 0 < z := by by_contra! bad; rw [show z = 0 by omega,zero_mul] at h; omega
  have g := Nat.mul_lt_mul_of_pos_left e p
  rw [←mul_assoc] at g
  exact g.not_ge (u.trans (Nat.mul_le_mul_right _ h))

/-- A selected value clearing every inhabited test is within the
requested factor of any feasible competitor. The zero case needs
only the starting test and the coarse ratio bound. -/
theorem sufficient (h : baseline s R a z) (start : r.meets s a y 0)
    (accept : ∀ j : Fin (r.steps R), r.meets s a z j.val → r.meets s a y j.val) :
    r.within s y z := by
  by_cases pos : a = 0
  · subst a
    cases s <;> simp [baseline,meets,within] at h start ⊢
    · rw [h,zero_mul]; exact Nat.zero_le _
    rw [start,zero_mul]; exact Nat.zero_le _
  by_contra bad
  have climb (i : ℕ) (b : i ≤ r.steps R) : r.meets s a y i ∨ r.meets s a z i := by
    induction i with
    | zero => exact .inl start
    | succ i ih =>
      apply Or.inr
      apply r.next _ bad
      exact (ih (by omega)).elim id (accept ⟨i,b⟩)
  apply r.impossible (Nat.pos_of_ne_zero pos) h
  cases e : r.steps R with
  | zero =>
    have u : r.meets s a z 1 := r.next start bad
    exact r.earlier u (by omega)
  | succ i =>
    have b : i < r.steps R := by omega
    have u := r.next ((climb i b.le).elim id (accept ⟨i,b⟩)) bad
    exact u

end TriAPX.Source.Ratio
