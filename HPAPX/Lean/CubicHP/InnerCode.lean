module

public import CubicHP.TesterReduction
public import Mathlib.Algebra.Ring.Fin

/-! Binary inner-product code. Toggling a coordinate where the
    two symbols differ exchanges all agreements and disagreements. -/
@[expose] public section
namespace CubicHP.Witness
open Clause Constraint
variable {k : ℕ}

def dot (x y : Assignment k) : Bit := ∑ i, x i * y i
def toggle (j : Fin k) (y : Assignment k) : Assignment k :=
  fun i => if i = j then neg (y i) else y i

theorem twice (j : Fin k) : Function.Involutive (toggle j) := by
  intro y
  funext i
  by_cases e : i = j <;> simp [toggle,e,involutive]

theorem dot_toggle (j : Fin k) (x y : Assignment k) :
    dot x (toggle j y) = x j * neg (y j) +
      ∑ i ∈ Finset.univ.erase j, x i * y i := by
  unfold dot
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  apply congrArg₂ (· + ·)
  · simp [toggle]
  · exact Finset.sum_congr rfl (fun i m => by simp [toggle,(Finset.mem_erase.mp m).1])

theorem switches {x z : Assignment k} {j : Fin k} (e : x j ≠ z j) (y : Assignment k) :
    dot x (toggle j y) ≠ dot z (toggle j y) ↔ dot x y = dot z y := by
  have bit : ∀ a b c d w : Bit, a ≠ b →
      (a*neg w + c ≠ b*neg w + d ↔ a*w + c = b*w + d) := by decide
  rw [dot_toggle,dot_toggle,dot,dot,← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ (fun i => z i * y i) (Finset.mem_univ j)]
  exact bit _ _ _ _ _ e

def book (x : Assignment k) : Assignment (2^k) :=
  fun i => dot x (finFunctionFinEquiv.symm i)

theorem distance_book {x z : Assignment k} (ne : x ≠ z) :
    2 * distance (book x) (book z) = 2^k := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
  let E : Fin (2^k) ≃ Assignment k := finFunctionFinEquiv.symm
  let f := fun i => E.symm (toggle j (E i))
  have rev : Function.Involutive f := by
    intro i
    simp only [f,Equiv.apply_symm_apply,twice j _,Equiv.symm_apply_apply]
  let A := Finset.univ.filter (fun i => book x i ≠ book z i)
  let B := Finset.univ.filter (fun i => ¬ book x i ≠ book z i)
  have flip (i) : f i ∈ A ↔ i ∈ B := by
    simp only [A,B,Finset.mem_filter,Finset.mem_univ,true_and,not_not]
    change dot x (E (f i)) ≠ dot z (E (f i)) ↔ dot x (E i) = dot z (E i)
    rw [show E (f i) = toggle j (E i) from E.apply_symm_apply _, switches hj]
  have eq : B.image f = A := by
    ext i
    constructor
    · intro m
      obtain ⟨u,h,rfl⟩ := Finset.mem_image.mp m
      exact (flip u).mpr h
    · intro a
      exact Finset.mem_image.mpr ⟨f i,(flip _).mp (by rwa [rev i]),rev _⟩
  have size : A.card + B.card = 2^k :=
    (Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => book x i ≠ book z i)).trans (by simp)
  rw [← eq,Finset.card_image_of_injective _ rev.injective] at size
  change 2*A.card = _
  rw [← eq,Finset.card_image_of_injective _ rev.injective,two_mul]
  exact size

end CubicHP.Witness
