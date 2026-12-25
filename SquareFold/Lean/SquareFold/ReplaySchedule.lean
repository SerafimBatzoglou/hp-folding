module

public import SquareFold.ReplayEvents

/-! Accumulate the price comparison over all events. Reversed
blocks in the marked comparison start at one and continue at two.
The two half contacts held in reserve can be spent on reentry. -/
@[expose] public section
namespace SquareFold.Replay

/-- A reverse chronological list of events and its translated inputs,
final mode and nominal charge, excluding cap adjustments. The caller
uses the last-site option only at the end of a nonempty list. -/
inductive Schedule (marked : Bool) : List Event → List Feed → ℕ → ℤ → Prop where
  | nil : Schedule marked [] [] 3 0
  | step {es fs m H e} (prev : Schedule marked es fs m H)
      (ok : admissible marked m e) :
      Schedule marked (e::es) (translate marked m e :: fs)
        (translate marked m e).mode (dues marked m e + H)

def total (fs : List Feed) := (fs.map Feed.price).sum

variable {marked : Bool} {es : List Event} {fs : List Feed} {m : ℕ} {H : ℤ}

theorem Schedule.legal (h : Schedule marked es fs m H) : Legal marked fs m := by
  induction h with
  | nil => exact .nil
  | step _ ok ih => exact .add ih (offered ok)

theorem Schedule.total_price (h : Schedule marked es fs m H) :
    H + reserve marked m ≤ total fs := by
  induction h with
  | nil => simp [reserve,crossed,total]
  | step _ ok ih =>
    have := budget ok
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem mode_limit (m : ℕ) (marked : Bool) (e : Event) :
    (translate marked m e).mode ≠ 3 ∧ ((translate marked m e).mode = 1 →
      m = 3 ∧ (marked = false → dues marked m e = 4)) := by
  cases e with
  | pair i j =>
    rw [translate]
    split <;> simp [ordinary,beginning,base]
  | last i j =>
    rw [translate]
    split <;> simp [ending,beginning,base]
  | back a b =>
    simp only [translate,backFeed,dues]
    split
    · simp
    split <;> simp_all

theorem Schedule.single (h : Schedule marked es fs m H) :
    (m = 3 → H = 0) ∧ (m = 1 → marked = false → H = 4) := by
  induction h with
  | nil => simp
  | @step es fs m H e _ _ ih =>
    obtain ⟨a,b⟩ := mode_limit m marked e
    refine ⟨fun e => (a e).elim,fun h f => ?_⟩
    rw [(b h).2 f,ih.1 (b h).1,add_zero]

theorem Schedule.guarantee (h : Schedule marked es fs m H) :
    ∃ r, Path fs m r ∧ (H ≤ r.value + total fs + 1 ∨ H = 4 ∧ m = 1 ∧ marked = false) := by
  obtain ⟨r,p,b⟩ := closed marked h.legal
  refine ⟨r,p,?_⟩
  have a := h.total_price
  have e := h.single
  unfold reserve at a
  unfold threshold at b
  split at b
  · rename_i t
    simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at t
    exact Or.inr ⟨e.2 t.2 t.1,t.2,t.1⟩
  exact Or.inl (by omega)

/-- A physical realization will need to account for the caps and
any opening credit. The exceptional lone reversed match has no
outside credit and is absorbed by the score-two convention. -/
theorem Schedule.realized (h : Schedule marked es fs m H) (v adjustment : ℤ)
    (lo : 2 ≤ v) (single : m = 1 → adjustment ≤ 0)
    (pay : ∀ r, Path fs m r → r.value + total fs + adjustment ≤ 2*v) :
    H + adjustment ≤ 2*v + 1 := by
  obtain ⟨r,p,a|⟨e,c,_⟩⟩ := h.guarantee
  · have := pay r p
    omega
  have := single c
  omega

end SquareFold.Replay
