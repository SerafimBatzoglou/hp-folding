module

public import HP3D.Averages

/-! Every finite state labeling of consecutive positions in a sample
gives a nonnegative circulation of unit mass. -/
@[expose] public section
namespace HP3D.Profile
open Finset

variable {A V : Type}

structure Walk (A V : Type) where
  tail : A → V
  head : A → V
  read : Gaps → ℕ → A
  next : ∀ a i, tail (read a (i+1)) = head (read a i)

structure Circulation [Fintype A] (W : Walk A V) (p : A → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ p j
  mass : ∑ j, p j = 1
  balance : ∀ φ : V → ℝ, ∑ j, p j * (φ (W.head j) - φ (W.tail j)) = 0

namespace Walk
variable [Fintype A] [DecidableEq A] (W : Walk A V) (L : Limit)

noncomputable def flow (j : A) := L.rate fun a i => decide (W.read a i = j)

theorem integrate (w : A → ℝ) :
    Avg L (fun a i => w (W.read a i)) (∑ j, W.flow L j * w j) := by
  simp_rw [mul_comm (W.flow L _)]
  have h := Avg.sum (L:=L) (F:=fun j a i =>
    w j * indicator (fun u k => decide (W.read u k = j)) a i)
    (V:=fun j => w j * W.flow L j) univ (fun j _ => (Avg.test _ _).mul (w j))
  apply h.congr
  intro u i
  simp [indicator]

omit [DecidableEq A] in
theorem potential (φ : V → ℝ) :
    Avg L (fun a i => φ (W.head (W.read a i)) - φ (W.tail (W.read a i))) 0 := by
  have p := Avg.cancel L (fun a i => φ (W.tail (W.read a i)))
    (∑ j, |φ (W.tail j)|) (by
      intro a i
      exact single_le_sum (f:=fun j => |φ (W.tail j)|) (fun _ _ => abs_nonneg _) (mem_univ _))
  simpa only [W.next] using p

theorem law : Circulation W (W.flow L) where
  nonneg _ := (L.rate_bounds _).1
  mass := by
    have h := W.integrate L (fun _ => 1)
    simp only [mul_one] at h
    exact h.unique (Avg.const _ _)
  balance φ := (W.integrate L _).unique (W.potential L φ)

theorem event (g : A → Bool) :
    L.rate (fun a i => g (W.read a i)) = ∑ j, W.flow L j * if g j then 1 else 0 :=
  (Avg.test _ _).unique (W.integrate L (fun j => if g j then 1 else 0))

end Walk

theorem Circulation.dual [Fintype A] {W : Walk A V} {p : A → ℝ}
    (h : Circulation W p) (f : A → ℝ) (φ : V → ℝ) (b : ℝ)
    (checks : ∀ j, b + φ (W.head j) - φ (W.tail j) ≤ f j) :
    b ≤ ∑ j, p j * f j := by
  calc
    b = (∑ j, p j)*b + (∑ j, p j * (φ (W.head j) - φ (W.tail j))) := by
      rw [h.mass,h.balance,one_mul,add_zero]
    _ ≤ _ := by
      rw [sum_mul,← sum_add_distrib]
      apply sum_le_sum
      intro j _
      rw [← mul_add,← add_sub_assoc]
      exact mul_le_mul_of_nonneg_left (checks j) (h.nonneg j)

namespace Joint
open Scan

abbrev Arc := {p : Symbol × Symbol // arc p.1 p.2 = true}

def edge (a : Gaps) (i : ℕ) : Arc :=
  ⟨(path a (i+1),path a (i+2)),path_arc a (i+1)⟩

def graph : Walk Arc Symbol where
  tail j := j.val.1
  head j := j.val.2
  read := edge
  next _ _ := rfl

theorem joint (L : Limit) : Circulation graph (graph.flow L) := graph.law L

end Joint
end HP3D.Profile
