module

public import HP3D.WindowBasic

/-! The source bits and the target probe in each isolated-pair event. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

namespace Local
open Scan

open Scene Lower.Patch
namespace Mask
open Expr

theorem both_read (x y : Expr) (a : Gaps) (i : ℕ) :
    (both x y).input a i = true ↔ x.input a i ∧ y.input a i := (Bool.and_eq_true ..).to_iff
theorem either_read (x y : Expr) (a : Gaps) (i : ℕ) :
    (either x y).input a i = true ↔ x.input a i ∨ y.input a i := (Bool.or_eq_true ..).to_iff
theorem not_read (x : Expr) (a : Gaps) (i : ℕ) :
    (inv x).input a i = true ↔ ¬x.input a i := by simp [input,negated]
theorem back_read (x : Expr) (a : Gaps) (i : ℕ) :
    (back x).input a i = x.input a (i-1) := rfl
theorem step_read (x : Expr) (a : Gaps) (i : ℕ) :
    (step x).input a i = x.input a (i+1) := rfl

namespace Pair
abbrev Code := Isolated.Code

def source (late inner : Bool) :=
  both (both (back d) d) (both (eqBit late (back (back d))) (eqBit inner (step d)))

theorem src_eq (c : Code) : (source c.1 c.2.1).input = Isolated.source c := by
  funext a i
  rw [Bool.eq_iff_iff]
  simp only [source,Isolated.source,decide_eq_true_eq,both_read,bit,back_read,step_read,and_assoc]
  rfl

def branch (late : Bool) (j : Fin 3) :=
  if j = 2 then f else both (inv f) (eqBit (decide (j = 1)) (both (lit (!late)) (back f)))

theorem branch_read (late : Bool) (j : Fin 3) (a : Gaps) (i : ℕ) :
    (branch late j).input a i ↔ j = Isolated.choose late (firstD a i) (firstD a (i-1)) := by
  have v : ∀ (t : Bool) (n : Fin 3) (x y : Bool),
      (if n = 2 then x else !x && decide (decide (n = 1) = (!t && y))) = true ↔
      n = Isolated.choose t x y := by
    intro t n x y
    cases x <;> cases y <;> cases t <;> simp [Isolated.choose] <;> omega
  rw [← v]
  unfold branch
  split
  · rfl
  simp only [both_read,not_read,bit,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true']
  change (¬ firstD a i = true) ∧ _ ↔ firstD a i = false ∧ _
  rw [Bool.not_eq_true]
  rfl

def host (c : Code) := both (back m) (both pos (both
  (if c.2.1 then inv (step m) else lit true) (both
  (if c.1 then inv (back (back m)) else either (back safe) (back f))
  (branch c.1 c.2.2))))

theorem host_eq (c : Code) : (host c).input = Isolated.host c := by
  have fm : m.input = reserved := rfl
  have fp : pos.input = positive := rfl
  have fs : safe.input = Release.safePos := rfl
  have ff : f.input = firstD := rfl
  have h (a : Gaps) (i : ℕ) : (lit true).input a i := rfl
  obtain ⟨l,k,j⟩ := c
  funext a i
  rw [Bool.eq_iff_iff]
  cases l <;> cases k <;>
    simp [host,Isolated.host,both_read,either_read,not_read,step_read,back_read,
      fm,fp,fs,ff,h,branch_read]

def src (c : Code) := 46 + 2*c.1.toNat + c.2.1.toNat
def dst (c : Code) := 50 + 6*c.1.toNat + 3*c.2.1.toNat + c.2.2.val
def view (n : ℕ) : View :=
  if n < 50 then ⟨source (decide (48 ≤ n)) (decide (n%2=1)),3⟩
  else ⟨host (decide (56 ≤ n),decide ((n-50)%6 ≥ 3),⟨(n-50)%3,by omega⟩),3⟩

end Pair

end Mask
end Local
end
end HP3D.Profile
