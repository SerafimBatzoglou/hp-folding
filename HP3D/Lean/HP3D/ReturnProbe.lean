module

public import HP3D.RegularFree

/-! Observe clearances in a finite family of independently shifted rows. An observable may be blind to an arbitrary specified set of rows. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


noncomputable section

variable {ι β : Type}

def hit (f : β → Bool) (b : β) : ℝ := if f b then 1 else 0

def frequency [Fintype β] (f : β → Bool) := expect (hit f)

structure Probe (ι β : Type) where
  row : ℕ → ι
  free : ℕ → β → Bool
  extra : β → Bool
  implies : ∀ b, extra b = true → free 0 b = true

namespace Probe

variable (p : Probe ι β)

def tail (x : ι → β) : ℕ → ℕ → ℕ
  | 0, i => i
  | m+1, i => if p.free i (x (p.row i)) then tail x m (i+1) else i

def observe (m : ℕ) (x : ι → β) : Side :=
  if p.free 0 (x (p.row 0)) then (p.tail x m 1,p.extra (x (p.row 0))) else (0,false)

theorem tail_congr {m i : ℕ} {x y : ι → β}
    (h : ∀ j, i ≤ j → j < i+m → x (p.row j) = y (p.row j)) :
    p.tail x m i = p.tail y m i := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    rw [tail,tail,h i le_rfl (by omega),ih (i:=i+1) (fun j a b => h j (by omega) (by omega))]

theorem congr {m : ℕ} {x y : ι → β}
    (h : ∀ j ≤ m, x (p.row j) = y (p.row j)) : p.observe m x = p.observe m y := by
  rw [observe,observe,h 0 (by omega),p.tail_congr (show ∀ j, 1 ≤ j → j < 1+m →
    x (p.row j) = y (p.row j) from fun j _ hj => h j (by omega))]

def Fresh (m : ℕ) := ∀ i j, i < j → j ≤ m → p.row j ≠ p.row i

def Away (m : ℕ) (s : ι) := ∀ i ≤ m, p.row i ≠ s

variable [Fintype β] [Nonempty β]

def rates : Rates where
  pair := fun i => frequency (p.free i)
  triple := frequency p.extra
  unit i := by
    constructor
    · rw [← expect.const (α:=β) 0]
      exact expect.mono (fun x => by simp [hit]; split <;> norm_num)
    rw [← expect.const (α:=β) 1]
    exact expect.mono (fun x => by simp [hit]; split <;> norm_num)
  near := by
    constructor
    · rw [← expect.const (α:=β) 0]
      exact expect.mono (fun x => by simp [hit]; split <;> norm_num)
    apply expect.mono
    intro x
    by_cases e : p.extra x = true
    · simp [hit,e,p.implies x e]
    simp [hit,e]
    split <;> norm_num

end Probe

end

end HP3D.Profile.Runs.Returns
