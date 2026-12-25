module

public import FccHP.ScanMain
public import NPComplete.CookLevin.Verifier.PairPreludeResources

/-! Scratch registers are local to a subexpression and never overlap either input tape. -/
@[expose] public section
namespace FccHP.Machine
open Scan Format NPComplete.BoundedWhile NPComplete.RAMToTM
variable {u a : Data} {B r s i n : ℕ} {σ τ υ : Store} {e ρ : Env} {x y : Term}

def Frame (r : ℕ) (σ τ : Store) := ∀ j, j < r ∨ 100 ≤ j → τ j = σ j

theorem Frame.refl (r : ℕ) (σ : Store) : Frame r σ σ := fun _ _ => rfl

theorem Frame.trans (p : Frame r σ τ) (q : Frame r τ υ) : Frame r σ υ :=
  fun j h => (q j h).trans (p j h)

theorem Frame.less (p : Frame r σ τ) (h : s ≤ r) : Frame s σ τ :=
  fun j v => p j (by omega)

theorem frame_write (σ : Store) (v : ℕ) (lo : r ≤ i) (hi : i < 100) :
    Frame r σ (writeReg σ i v) := fun j h => writeReg_diff σ i v j (by omega)

def tape (u a : Data) (t : Bool) := if t then a else u
def base (t : Bool) : ℕ := if t then 5 else 1
def lengthReg (t : Bool) : ℕ := if t then 4 else 3

structure Loaded (u a : Data) (B : ℕ) (σ : Store) : Prop where
  big : 100 ≤ B
  len : ∀ t, σ (lengthReg t) = (tape u a t).length
  low : ∀ t, 100 ≤ σ (base t)
  high : ∀ t, σ (base t) + (tape u a t).length ≤ B
  read : ∀ t j, j < (tape u a t).length → σ (σ (base t)+j) = cell (tape u a t) j

theorem base_lt (t : Bool) : base t < 6 := by cases t <;> decide
theorem len_lt (t : Bool) : lengthReg t < 6 := by cases t <;> decide

theorem Loaded.keep (h : Loaded u a B σ) (p : Frame r σ τ) (lo : 6 ≤ r) : Loaded u a B τ := by
  have b (t : Bool) := p (base t) (.inl ((base_lt _).trans_le lo))
  refine ⟨h.big,fun t => (p _ (.inl ((len_lt t).trans_le lo))).trans (h.len t),?_,?_,?_⟩
  · intro t; rw [b]; exact h.low t
  · intro t; rw [b]; exact h.high t
  intro t j v
  rw [b,p _ (.inr ((h.low _).trans (Nat.le_add_right _ _)))]
  exact h.read _ _ v

structure Local (r : ℕ) (ρ e : Env) (σ : Store) : Prop where
  below : ∀ j, ρ j < r
  value : ∀ j, σ (ρ j) = e j

theorem Local.keep (h : Local r ρ e σ) (p : Frame r σ τ) (lo : r ≤ s) : Local s ρ e τ :=
  ⟨fun j => (h.below j).trans_le lo,fun j => (p _ (.inl (h.below j))).trans (h.value j)⟩

end FccHP.Machine
