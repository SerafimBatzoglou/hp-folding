module

public import SquareFold.DrawingFollow

/-! Switching orientation discards the old pending sites, but
preserves their physical distance. An odd gap can occur only at
the head of either list. -/
@[expose] public section
namespace SquareFold.Drawing
open Replay (Gaps Record switched)

def EvenList (xs : Gaps) := ∀ n ∈ xs, n%2=0

structure Aligned (z : Record) : Prop where
  a : EvenList z.a.tail
  b : EvenList z.b.tail

variable {x y : Gaps} {z s : Record} {A d : ℤ} {M N : ℤ → Prop}

theorem EvenList.tail (h : EvenList x) : EvenList x.tail := by
  intro n hn
  exact h n (List.mem_of_mem_tail hn)

theorem EvenList.add (h : EvenList x.tail) (k : EvenList y) :
    EvenList (x++y).tail := by
  cases x with
  | nil => exact k.tail
  | cons a x =>
    intro n hn
    rcases List.mem_append.mp (show n ∈ x++y from hn) with u|v
    · exact h _ u
    exact k _ v

theorem EvenList.drop (h : EvenList x.tail) (n : ℕ) : EvenList (x.drop n).tail := by
  intro i m
  rw [List.tail_drop,←List.drop_tail] at m
  exact h _ (List.mem_of_mem_drop m)

theorem Aligned.move {w : ℕ} (h : Aligned z) (use : Replay.move z w = some s) :
    Aligned s := by
  obtain ⟨i,j,_,_,_,_,_,_,_,_,_,rfl⟩ := decoded use
  exact ⟨h.a.drop i,h.b.drop j⟩

theorem Aligned.follow {n w : ℕ} (h : Aligned z) (use : Replay.follow n z w = some s) :
    Aligned s := by
  induction n generalizing z w with
  | zero => exact Option.some.inj use ▸ h
  | succ n ih =>
    rw [Replay.follow] at use
    split at use
    · exact Option.some.inj use ▸ h
    cases e : Replay.move z (w%4096-1) with
    | none => simp [e] at use
    | some t =>
      rw [e,Option.bind_some] at use
      exact ih (h.move e) use

theorem Aligned.cover (h : Aligned z) (eq : Replay.covers z s = true) : Aligned s := by
  simp only [Replay.covers,Bool.and_eq_true,beq_iff_eq] at eq
  exact ⟨eq.1.1.1 ▸ h.a,eq.1.1.2 ▸ h.b⟩

theorem Chain.even (a : Chain x A M) (h : EvenList x) : A%2=0 := by
  induction a with
  | nil => rfl
  | @step n d r xs M _ _ size _ _ ih =>
    have := ih h.tail
    have := h n List.mem_cons_self
    have := size.parity
    omega

theorem Chain.switched (a : Chain x A M) (h : EvenList x.tail)
    (test : x.headD 0 % 2 ≠ 1)
    (b : Chain (3::y.tail) d (fun i => M (A+i))) :
    Chain (Replay.switched x y) (A+d) M := by
  have ev : EvenList x := by
    cases x with
    | nil => intro n hn; simp at hn
    | cons m xs =>
      rw [List.headD_cons] at test
      intro n hn
      rcases List.mem_cons.mp hn with rfl|u
      · omega
      exact h n u
  have par := a.even ev
  have := a.minimum
  have := a.sizes.lower
  have lo : x.isEmpty ≠ true → 2 ≤ A := by
    intro u
    have : 0 < x.length := by cases x <;> simp_all
    omega
  cases b with
  | @step _ e r _ _ _ _ size _ tail =>
    have le : 3 ≤ r := size.lower
    have odd : r%2=1 := size.parity
    rw [← add_assoc]
    apply step a.first
    · split <;> decide
    · split
      · constructor <;> simp <;> omega
      have := lo ‹_›
      constructor <;> simp <;> omega
    · split <;> simp
    simpa only [add_assoc] using tail

end SquareFold.Drawing
