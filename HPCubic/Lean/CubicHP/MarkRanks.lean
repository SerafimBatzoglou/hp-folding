module

public import CubicHP.WideGaps

/-! Index by the nonempty targets of size at least three. Positions
are one-based prefix lengths. Index zero denotes the empty prefix. -/
@[expose] public section
namespace CubicHP.Ratio.LocalPlan
noncomputable section

def marked (r : Row) (j : ℕ) : Prop := 3 ≤ r.y j

def pos (r : Row) (j : ℕ) :=
  if j = 0 then 0 else tally.locate (marked r) r.len (j-1) + 1

def atMark (r : Row) (j : ℕ) := pos r j - 1

variable {r : Row} {b : Fin 2} {flag : Bool} {i j n : ℕ}

@[simp] theorem pos_zero (r : Row) : pos r 0 = 0 := by simp [pos]

theorem count_marks (r : Row) (j : ℕ) : marks r j = tally (marked r) j := by
  rw [tally.sum]
  unfold marks
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> simp_all [marked]
  omega

theorem rank (l : 0 < j) (h : j ≤ marks r r.len) :
    atMark r j < r.len ∧ 3 ≤ r.y (atMark r j) ∧
    marks r (atMark r j) = j-1 ∧ atMark r j + 1 = pos r j := by
  rw [count_marks] at h
  have e := tally.locate_spec (p := marked r) (n := r.len) (r := j-1) (by omega)
  rw [atMark,pos,ite_eq_right (by omega),Nat.add_sub_cancel,count_marks]
  exact ⟨e.1,e.2.1,e.2.2,rfl⟩

theorem pos_info (h : j ≤ marks r r.len) :
    pos r j ≤ r.len ∧ marks r (pos r j) = j := by
  by_cases e : j = 0
  · simp [e,marks]
  obtain ⟨a,t,f,m⟩ := rank (by omega) h
  rw [← m,marks_step,ite_eq_left t]
  omega

theorem increasing (a : i < j) (h : j ≤ marks r r.len) : pos r i < pos r j := by
  have f := (pos_info (a.le.trans h)).2
  have g := (pos_info h).2
  rw [count_marks] at f g
  by_contra! l
  have := tally.mono (marked r) l
  omega

theorem positions (a : i ≤ j) (h : j ≤ marks r r.len) : pos r i ≤ pos r j := by
  rcases a.eq_or_lt with rfl|l
  · exact le_rfl
  exact (increasing l h).le

namespace Short

theorem no_mark_between (a : Short r b flag) (l : i ≤ n) (h : n ≤ r.len) (e : marks r n = marks r i) :
    excess r flag b.val n = excess r flag b.val i ∧ wide r n = wide r i := by
  induction n, l using Nat.le_induction with
  | base => exact ⟨rfl,rfl⟩
  | succ n l ih =>
    have t : marks r i ≤ marks r n := by
      rw [count_marks,count_marks]
      exact tally.mono _ l
    rw [marks_step] at e
    have z : r.y n < 3 := by split at e <;> omega
    obtain ⟨x,y⟩ := ih (by omega) (by split at e <;> omega)
    have m := a.exact (k := n+1) h
    have w := a.exact (k := n) (by omega)
    rw [fees_step,plain_fee z] at m
    have := a.sorted n h
    have d : ¬wideAt r n := fun g => z.not_ge g.1
    rw [wide_step,ite_eq_right d]
    unfold Row.y at m
    omega

theorem skip (a : Short r b flag) (l : 0 < j) (h : j ≤ marks r r.len) :
    excess r flag b.val (atMark r j) = excess r flag b.val (pos r (j-1)) ∧
    wide r (atMark r j) = wide r (pos r (j-1)) := by
  have z := rank l h
  have x := increasing (i := j-1) (by omega) h
  have t := pos_info (r := r) (j := j-1) (by omega)
  exact a.no_mark_between (by omega) z.1.le (by omega)

theorem jump (a : Short r b flag) (l : 0 < j) (h : j ≤ marks r r.len) :
    excess r flag b.val (pos r j) + fee r flag b.val (atMark r j) =
      excess r flag b.val (pos r (j-1)) + 3*r.y (atMark r j) := by
  have z := rank l h
  have x := a.exact (pos_info h).1
  have y := a.exact z.1.le
  have := a.sorted _ z.1
  have := (a.skip l h).1
  rw [← z.2.2.2,fees_step] at x
  rw [← z.2.2.2]
  unfold Row.y
  omega

theorem gap (a : Short r b flag) (l : 0 < j) (h : j ≤ marks r r.len) :
    wide r (pos r j) = wide r (pos r (j-1)) +
      if pos r (j-1)+1 < pos r j then 1 else 0 := by
  obtain ⟨x,g,c,e⟩ := rank l h
  have v := (a.skip l h).2
  have f := a.mark_order x g
  have before := increasing (i := j-1) (by omega) h
  have same : wideAt r (atMark r j) ↔ pos r (j-1)+1 < pos r j := by
    refine ⟨fun w => ?_,fun d => ⟨g,?_⟩⟩
    · by_contra! u
      have t := (rank (r := r) (j := j-1) (by
        by_contra! z
        rw [Nat.eq_zero_of_le_zero z,pos_zero] at u
        omega) (by omega))
      exact w.2.not_ge (by rw [show atMark r j - 1 = atMark r (j-1) by omega]; exact t.2.1)
    · by_contra! u
      have z := (pos_info (r := r) (j := j-1) (by omega)).2
      rw [count_marks] at c z
      have p := tally.before (p := marked r) (show atMark r j-1 < atMark r j by omega) u
      have := tally.mono (marked r) (show pos r (j-1) ≤ atMark r j-1 by omega)
      omega
  rw [← e,wide_step,v]
  simp only [same,e]

end Short
end
end CubicHP.Ratio.LocalPlan
