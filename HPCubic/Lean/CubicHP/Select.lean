module

public import CubicHP.Enumerate

/-! Deterministic maximization over short routes. Score zero tags an invalid
description. On ties use the last code, even if the optimum has no contacts. -/
@[expose] public section
namespace CubicHP.Ratio.Search

def winner (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => if f (winner f n) ≤ f n then n else winner f n

theorem winner_lt (f : ℕ → ℕ) (n : ℕ) (h : 0 < n) : winner f n < n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [winner]
    split
    · omega
    cases n with
    | zero => exact Nat.zero_lt_one
    | succ n => exact Nat.lt_succ_of_lt (ih (Nat.succ_pos _))

theorem winner_le (f : ℕ → ℕ) (n : ℕ) : winner f n ≤ n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact (winner_lt f _ (Nat.succ_pos _)).le

theorem wins (f : ℕ → ℕ) {i n : ℕ} (hi : i < n) : f i ≤ f (winner f n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [winner]
    split <;> rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | h
    · exact (ih h).trans (by assumption)
    · rw [h]
    · exact ih h
    · rw [h]; omega

def passes (w : Word) (p : Path) : Prop :=
  p.length = w.length ∧
  (∀ i < p.length, ∀ j < p.length, point p i = point p j → i = j)

instance (w : Word) (p : Path) : Decidable (passes w p) := by
  unfold passes
  infer_instance

def merit (w : Word) (p : Path) :=
  if passes w p then hits w p + 1 else 0

def choose (b : ℕ) (w : Word) : Path :=
  let path := decode w.length b
  path (winner (merit w ∘ path) (count w.length b))

theorem choose_legal (b : ℕ) (w : Word) :
    Short b (choose b w) ∧ ∀ d ∈ choose b w, d ∈ dirs :=
  decoded _ _ _

theorem dominates {b : ℕ} {w : Word} {p : Path}
    (short : Short b p) (legal : ∀ d ∈ p, d ∈ dirs) (valid : passes w p) :
    passes w (choose b w) ∧ hits w p ≤ hits w (choose b w) := by
  obtain ⟨t,lt,e⟩ := complete short valid.1.le legal
  have h := wins (merit w ∘ decode w.length b) lt
  change merit w (decode w.length b t) ≤ merit w (choose b w) at h
  rw [e,merit,ite_eq_left valid,merit] at h
  split at h
  · exact ⟨by assumption, by omega⟩
  omega

theorem maximizes {b : ℕ} (hb : 0 < b) : Maximizes b (choose b) := by
  intro w
  have h := (dominates ((short_vertical w.length).mono hb)
    (vertical _).steps (w := w) ⟨List.length_replicate,(vertical _).simple⟩).1
  obtain ⟨sh,leg⟩ := choose_legal b w
  refine ⟨⟨h.1,⟨leg,h.2⟩,sh⟩,fun p a => ?_⟩
  exact (dominates a.short a.route.steps
    (w := w) ⟨a.span,a.route.simple⟩).2

end CubicHP.Ratio.Search
