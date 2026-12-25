module

public import FccHP.RamFCC
public import FccHP.FinishRaw

/-! A shared invariant for building and copying output strings. Only the written prefix and scratch may change. -/
@[expose] public section
namespace FccHP.Stream
open Scan Format Machine NPComplete.BoundedWhile NPComplete.RAMToTM
variable {u a : Data} {B r s i j n : ℕ} {σ τ υ : Store} {f : ℕ → ℕ} {p : Program}

structure Segment (r : ℕ) (σ : Store) (f : ℕ → ℕ) (i : ℕ) (τ : Store) : Prop where
  reg : ∀ j, j < 8 → τ j = σ j
  index : τ 8 = i
  made : ∀ j, j < i → τ (r+j) = f j
  other : ∀ j, 100 ≤ j → (j < r ∨ r+i ≤ j) → τ j = σ j

theorem begin_seg (r : ℕ) (σ : Store) (f : ℕ → ℕ) :
    Segment r σ f 0 (writeReg σ 8 0) :=
  ⟨fun _ h => writeReg_diff _ _ _ _ (by omega),by simp,by intro j h; omega,
    fun _ h _ => writeReg_diff _ _ _ _ (by omega)⟩

theorem Segment.keep (h : Segment r σ f i τ) (e : Machine.Frame 9 τ υ) (lo : 100 ≤ r) :
    Segment r σ f i υ :=
  ⟨fun j v => (e j (.inl (by omega))).trans (h.reg _ v),
    (e _ (.inl (by decide))).trans h.index,
    fun j v => (e _ (.inr (by omega))).trans (h.made _ v),
    fun j v p => (e _ (.inr v)).trans (h.other _ v p)⟩

theorem Segment.next (h : Segment r σ f i τ) (lo : 100 ≤ r) :
    Segment r σ f (i+1) (writeReg (writeReg τ (r+i) (f i)) 8 (i+1)) := by
  constructor
  · intro j hj
    rw [writeReg_diff _ _ _ _ (by omega),writeReg_diff _ _ _ _ (by omega),h.reg _ hj]
  · simp
  · intro j hj
    rw [writeReg_diff _ _ _ _ (by omega)]
    rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with eq|lt
    · subst j; simp
    rw [writeReg_diff _ _ _ _ (by omega),h.made _ lt]
  intro j hj e
  rw [writeReg_diff _ _ _ _ (by omega),writeReg_diff _ _ _ _ (by omega),h.other _ hj (by omega)]

end FccHP.Stream
