module

public import CubicHP.ClipBudget

/-! Recompute a prefix by testing surviving boundaries. The low bit
is the preceding piece's readiness to lend its last ordinary marker.
The high part is a count, net of any loan. -/
@[expose] public section
namespace CubicHP.Ratio.Suffix
noncomputable section
open scoped Classical

/-- Fold over surviving nonzero boundaries, in increasing order. -/
def visit {α : Type} (p : ℕ → Prop) (f : ℕ → α → α) (base : α) (n : ℕ) : ℕ → α
  | 0 => base
  | j+1 =>
    let a := visit p f base n j
    if Survives p (j+1) n then f (j+1) a else a

def run {α : Type} (p : ℕ → Prop) (f : ℕ → α → α) (base : α) (n : ℕ) :=
  visit p f base n n

variable {p : ℕ → Prop} {i n N : ℕ}

theorem Piece.visit_eq {α : Type} (h : Piece p i n) (f : ℕ → α → α) (base : α)
    (j : ℕ) (a : j < n) : visit p f base n j = visit p f base i j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [visit,visit,ih (by omega)]
    have := survives_step h (show j+1 < n from a)
    split_ifs <;> tauto

theorem visit_past {α : Type} (p : ℕ → Prop) (f : ℕ → α → α) (base : α)
    {j : ℕ} (a : i ≤ j) : visit p f base i j = run p f base i := by
  induction j, a using Nat.le_induction with
  | base => rfl
  | succ j h ih =>
    rw [visit,ite_eq_right (fun e => by have := e.1; omega)]
    exact ih

theorem Piece.run_eq {α : Type} (h : Piece p i n) (f : ℕ → α → α) (base : α) :
    run p f base n = f n (run p f base i) := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ h.lt)
  | succ n =>
    have t : Survives p (n+1) (n+1) := ⟨le_rfl,fun j a b => by omega⟩
    change visit p f base (n+1) (n+1) = _
    rw [visit,ite_eq_left t,h.visit_eq f base n (by omega),visit_past p f base (by have := h.lt; omega)]

abbrev Menu := ℕ → ℕ → ℕ

/-- The upper guard is redundant for a legal offer, and bounds
the state even on queries outside the reading. -/
def net (b code : ℕ) := min (min b 227) (max 1 (code/2))

def push (p : ℕ → Prop) (o : Menu) (n u : ℕ) :=
  2*(u/2 + net (sites p (prev p n) n) (o n u)) + o n u % 2

def state (p : ℕ → Prop) (o : Menu) := run p (push p o) 0
def markers (p : ℕ → Prop) (o : Menu) (n : ℕ) := state p o n / 2

theorem net_exact {b code : ℕ} (l : 1 ≤ code/2) (s : code/2 ≤ b) (u : code/2 ≤ 227) :
    net b code = code/2 := by
  unfold net
  omega

theorem bounded (p : ℕ → Prop) (o : Menu) (n j : ℕ) :
    visit p (push p o) 0 n j ≤ 455*j := by
  induction j with
  | zero => simp [visit]
  | succ j ih =>
    rw [visit]
    split
    · unfold push net at *
      omega
    · omega

theorem Piece.prev_eq (h : Piece p i n) : prev p n = i := by
  have a := h.lt
  exact le_antisymm (le_of_not_gt fun l => by
    have b := Search.winner_lt (rating p n) n (by omega)
    have t := Search.wins (rating p n) a
    change rating p n i ≤ rating p n (prev p n) at t
    unfold rating at t
    rw [ite_eq_left h.valid,ite_eq_right (h.last _ l b).not_ge] at t
    omega) (prior h.valid h.lt)

theorem Piece.update (h : Piece p i n) (o : Menu) :
    let code := o n (state p o i)
    markers p o n = markers p o i + net (sites p i n) code ∧
    state p o n % 2 = code % 2 := by
  have e : state p o n = push p o n (state p o i) := h.run_eq _ _
  unfold push at e
  rw [h.prev_eq] at e
  unfold markers
  dsimp only
  omega

theorem scan (a : Balanced p N) (o : Menu) : Scan p N (markers p o) := by
  refine ⟨a,by simp [markers,state,run,visit],?_⟩
  intro i n _ h
  have := (h.update o).1
  have := h.counts
  unfold net at *
  omega

end
end CubicHP.Ratio.Suffix
