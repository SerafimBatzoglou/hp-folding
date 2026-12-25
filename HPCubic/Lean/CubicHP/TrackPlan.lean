module

public import CubicHP.TrackJoin

/-! An evaluator for a partition specified by a Boolean boundary test.
At a seam the evaluator returns the center, with no call to a route. -/
@[expose] public section
namespace CubicHP.Ratio.Slide.Board
open Weave

abbrev Plans := ℕ → ℕ → Line

def seam (s : Board) (cut : ℕ → Bool) (i : ℕ) :=
  i = 0 ∨ i = s.width ∨ cut i = true

instance (s : Board) (cut : ℕ → Bool) (i : ℕ) : Decidable (s.seam cut i) := by
  unfold seam; infer_instance

structure Block (s : Board) (cut : ℕ → Bool) (a b : ℕ) : Prop where
  lt : a < b
  bound : b ≤ s.width
  first : s.seam cut a
  last : s.seam cut b
  gap : ∀ i, a < i → i < b → ¬s.seam cut i

def before (s : Board) (cut : ℕ → Bool) (t j : ℕ) :=
  if s.seam cut j ∧ s.time j ≤ t then j+1 else 0

def after (s : Board) (cut : ℕ → Bool) (a j : ℕ) :=
  if s.seam cut j ∧ a < j then s.width+1-j else 0

def seek (s : Board) (cut : ℕ → Bool) (t : ℕ) :=
  Search.winner (s.before cut t) (s.width+1)

def nextAt (s : Board) (cut : ℕ → Bool) (a : ℕ) :=
  Search.winner (s.after cut a) (s.width+1)

def plot (s : Board) (cut : ℕ → Bool) (F : Plans) (t : ℕ) : Site :=
  let a := s.seek cut t
  if s.time a = t then diag a else move a (F a (s.nextAt cut a) (t-s.time a))

def terminal (s : Board) (free : Bool) (b : ℕ) := free && decide (b = s.width)

def Paid (s : Board) (cut : ℕ → Bool) (free : Bool) (F : Plans) : Prop :=
  ∀ a b, s.Block cut a b → (s.part a b).Draw (s.terminal free b) (F a b)

variable {s : Board} {a b i t : ℕ} {cut : ℕ → Bool} {F : Plans} {free : Bool}

theorem OK.latest (h : s.OK) (cut : ℕ → Bool) (t : ℕ) :
    s.seek cut t ≤ s.width ∧ s.seam cut (s.seek cut t) ∧ s.time (s.seek cut t) ≤ t ∧
      ∀ i ≤ s.width, s.seam cut i → s.time i ≤ t → i ≤ s.seek cut t := by
  have bound : s.seek cut t ≤ s.width :=
    Nat.le_of_lt_succ (Search.winner_lt _ _ (Nat.succ_pos _))
  have win (i : ℕ) (m : i ≤ s.width) (z : s.seam cut i) (e : s.time i ≤ t) :
      i+1 ≤ s.before cut t (s.seek cut t) := by
    have w := Search.wins (s.before cut t) (Nat.lt_succ_of_le m)
    rw [before,ite_eq_left ⟨z,e⟩] at w
    exact w
  have v := win 0 (Nat.zero_le _) (.inl rfl) (by rw [h.first]; omega)
  unfold before at v
  split at v <;> rename_i e
  · refine ⟨bound,e.1,e.2,fun i m z u => ?_⟩
    have q := win i m z u
    rw [before,ite_eq_left e] at q
    omega
  omega

theorem OK.predecessor (h : s.OK) (z : s.seam cut b) (u : b ≤ s.width) (l : 0 < b) :
    ∃ a, s.Block cut a b := by
  obtain ⟨_,x,y,p⟩ := h.latest cut (s.time b-1)
  have := h.strict l u
  have m : s.seek cut (s.time b-1) < b := by
    by_contra! r
    have := h.le r (h.latest cut (s.time b-1)).1
    omega
  refine ⟨_,m,u,x,z,?_⟩
  intro i low high w
  have v := h.strict high u
  have := p i (by omega) w (by omega)
  omega

theorem Block.next (v : s.Block cut a b) : s.nextAt cut a = b := by
  have l := v.lt
  have u := v.bound
  have m : s.nextAt cut a ≤ s.width :=
    Nat.le_of_lt_succ (Search.winner_lt _ _ (Nat.succ_pos _))
  have w : s.after cut a b ≤ s.after cut a (s.nextAt cut a) :=
    Search.wins _ (Nat.lt_succ_of_le u)
  rw [after,ite_eq_left ⟨v.last,l⟩,after] at w
  split at w <;> rename_i e
  · rcases lt_or_ge (s.nextAt cut a) b with r|r
    · exact False.elim (v.gap _ e.2 r e.1)
    omega
  omega

theorem OK.plot_seam (h : s.OK) (z : s.seam cut i) (l : i ≤ s.width) (F : Plans) :
    s.plot cut F (s.time i) = diag i := by
  obtain ⟨x,_,y,p⟩ := h.latest cut (s.time i)
  have e : s.seek cut (s.time i) = i := by
    have := p i l z le_rfl
    by_contra! q
    have := h.strict (show i < s.seek cut (s.time i) by omega) x
    omega
  simp [plot,e]

theorem Block.current (v : s.Block cut a b) (h : s.OK) (l : s.time a ≤ t)
    (r : t < s.time b) : s.seek cut t = a := by
  obtain ⟨x,z,y,p⟩ := h.latest cut t
  have m := p a (v.lt.le.trans v.bound) v.first l
  have n : s.seek cut t < b := by
    by_contra! u
    have := h.le u x
    omega
  exact m.eq_or_lt.elim Eq.symm (fun e => False.elim (v.gap _ e n z))

theorem Block.at_plot (v : s.Block cut a b) (h : s.OK)
    (p : s.Paid cut free F) (l : i ≤ s.time b - s.time a) :
    s.plot cut F (s.time a+i) = move a (F a b i) := by
  have gap := h.strict v.lt v.bound
  have m := v.lt
  have r := p a b v
  rcases l.eq_or_lt with rfl|u
  · rw [Nat.add_sub_of_le gap.le,h.plot_seam v.last v.bound]
    have e := r.pins (b-a) le_rfl
    simp only [part,Nat.add_sub_of_le m.le] at e
    rw [e,move_diag,Nat.add_sub_of_le m.le]
  by_cases e : i = 0
  · subst i
    have z := r.pins 0 (Nat.zero_le _)
    simp only [part,Nat.add_zero,Nat.sub_self] at z
    rw [Nat.add_zero,h.plot_seam v.first (v.lt.le.trans v.bound),z,move_diag,Nat.add_zero]
  unfold plot
  simp only [v.current h (show s.time a ≤ s.time a+i by omega) (by omega),
    ite_eq_right (show ¬ s.time a = s.time a+i by omega),v.next,Nat.add_sub_cancel_left]

theorem OK.assemble (h : s.OK) (p : s.Paid cut free F) :
    s.Draw free (s.plot cut F) := by
  have all (b : ℕ) (u : b ≤ s.width) (z : s.seam cut b) :
      (s.upto b).Draw (s.terminal free b) (s.plot cut F) := by
    induction b using Nat.strong_induction_on with
    | ind b ih =>
      by_cases e : b = 0
      · apply Draw.single (h.upto u) e
        subst b
        simpa only [h.first] using h.plot_seam z u F
      obtain ⟨a,v⟩ := h.predecessor z u (by omega)
      have d := ih a v.lt (v.lt.le.trans u) v.first
      have m := v.lt
      rw [show s.terminal free a = false by simp [terminal,show a ≠ s.width by omega]] at d
      exact d.append h v.lt u (p a b v) (fun _ => v.at_plot h p)
  have y := all s.width le_rfl (.inr (.inl rfl))
  rw [show s.terminal free s.width = free by simp [terminal]] at y
  exact y

end CubicHP.Ratio.Slide.Board
