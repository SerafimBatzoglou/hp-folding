module

public import FccHP.TableSingleton

/-! Flipping one coordinate interchanges agreements and disagreements. -/
@[expose] public section
namespace FccHP.Table
open Expander
variable {A : Type} [Fintype A] [DecidableEq A]

omit [Fintype A] in
theorem flip (i j : A) (ne : i ≠ j) (x : A → Bit) :
    err ((x+single i) i) ((x+single i) j) + err (x i) (x j) = 1 := by
  have e : ∀ a b : Bit, err (a+1) b + err a b = 1 := by
    have v : ∀ a b : Bit, a+1 = b ↔ a ≠ b := by decide
    intro a b
    unfold err
    by_cases c : a = b <;> simp [v,c]
  simpa [single,Ne.symm ne] using e (x i) (x j)

def gap (i j : A) := avg (fun x : A → Bit => err (x i) (x j))

theorem half (i j : A) (ne : i ≠ j) : gap i j = 1/2 := by
  let f := fun x : A → Bit => err (x i) (x j)
  have t : avg (fun x => f (x+single i)) = avg f := avg_equiv (Equiv.addRight (single i)) f
  have u : avg (fun x => f (x+single i) + f x) = 1 := by
    have point : (fun x => f (x+single i) + f x) = (fun _ : A → Bit => (1:ℚ)) :=
      funext (flip i j ne)
    rw [point,avg_const]
  rw [avg_add,t] at u
  change avg f = 1/2
  linarith

def error (f : (A → Bit) → Bit) (i : A) := avg (fun x => err (x i) (f x))

theorem unique (f : (A → Bit) → Bit) {i j : A}
    (hi : error f i < 1/4) (hj : error f j < 1/4) : i = j := by
  by_contra bad
  have p (x : A → Bit) : err (x i) (x j) ≤ err (x i) (f x) + err (x j) (f x) := by
    rw [err_comm (x j)]
    exact err_triangle _ _ _
  have t := avg_le p
  rw [avg_add] at t
  change gap i j ≤ error f i + error f j at t
  linarith only [hi,hj,t,half _ _ bad]

end FccHP.Table
