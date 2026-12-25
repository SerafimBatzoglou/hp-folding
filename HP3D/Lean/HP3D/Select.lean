module

public import HP3D.Enumerate

/-! Deterministic selectors for both branches. Score zero tags an invalid
description. On ties use the last code, even if the optimum has no contacts. -/
@[expose] public section
namespace HP3D.Search
open FccHP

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

def passes (slab : Bool) (w : Word) (p : Path) : Prop :=
  p.length = w.length ∧
  (∀ i < p.length, ∀ j < p.length, point p i = point p j → i = j) ∧
  (slab = true → ∀ i < p.length,
    0 < height (point p i) ∧ height (point p i) ≤ height p.sum)

instance (slab : Bool) (w : Word) (p : Path) : Decidable (passes slab w p) := by
  unfold passes
  infer_instance

def merit (slab : Bool) (w : Word) (p : Path) :=
  if passes slab w p then hits w p + 1 else 0

def choose (slab : Bool) (b : ℕ) (w : Word) : Path :=
  let path := decode w.length b
  path (winner (merit slab w ∘ path) (count w.length b))

theorem choose_legal (s : Bool) (b : ℕ) (w : Word) :
    Short b (choose s b w) ∧ ∀ d ∈ choose s b w, d ∈ dirs :=
  decoded _ _ _

theorem dominates {s : Bool} {b : ℕ} {w : Word} {p : Path}
    (short : Short b p) (legal : ∀ d ∈ p, d ∈ dirs) (valid : passes s w p) :
    passes s w (choose s b w) ∧ hits w p ≤ hits w (choose s b w) := by
  obtain ⟨t,lt,e⟩ := complete short valid.1.le legal
  have h := wins (merit s w ∘ decode w.length b) lt
  change merit s w (decode w.length b t) ≤ merit s w (choose s b w) at h
  rw [e,merit,ite_eq_left valid,merit] at h
  split at h
  · exact ⟨by assumption, by omega⟩
  omega

theorem maximizes {b : ℕ} (hb : 0 < b) : Maximizes b (choose false b) := by
  intro w
  have h := (dominates (s := false) ((short_vertical w.length).mono hb)
    (vertical _).steps (w := w) ⟨List.length_replicate,(vertical _).simple,by simp⟩).1
  obtain ⟨sh,leg⟩ := choose_legal false b w
  refine ⟨⟨h.1,⟨leg,h.2.1⟩,sh⟩,fun p a => ?_⟩
  exact (dominates (s := false) a.short a.route.steps
    (w := w) ⟨a.span,a.route.simple,by simp⟩).2

theorem optimal {b : ℕ} {w : Word} {p : Path} (h : Fits w b p) :
    Fits w b (choose true b w) ∧ hits w p ≤ hits w (choose true b w) := by
  obtain ⟨i,j⟩ := dominates (s := true) h.short h.route.steps
    (w := w) ⟨h.span,h.route.simple,fun _ => h.route.slab⟩
  obtain ⟨sh,leg⟩ := choose_legal true b w
  exact ⟨⟨i.1,⟨⟨leg,i.2.1⟩,i.2.2 rfl⟩,sh⟩,j⟩

def best (k m : ℕ) (a : Gaps) : Path := choose true ((k+1)*m) (body a)

theorem selects (k m : ℕ) : Selects k m (best k m) := by
  intro a e
  obtain ⟨p,h,eq⟩ := attained k a
  obtain ⟨ok,le⟩ := optimal h
  unfold best
  rw [← e]
  exact ⟨ok,le_antisymm (le_value ok) (eq ▸ le)⟩

end HP3D.Search
