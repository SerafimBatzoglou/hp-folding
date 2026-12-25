module

public import HP3D.WideDigits

/-! Addition, subtraction, scaling and sparse integer dot products for the packed sign test. -/
@[expose] public section
namespace HP3D.Wide
open Finset

structure Block where
  data : ℤ
  bound : ℕ

def Block.plus (x y : Block) : Block := ⟨x.data+y.data,x.bound+y.bound⟩
def Block.minus (x y : Block) : Block := ⟨x.data-y.data,x.bound+y.bound⟩
def Block.times (c : ℤ) (x : Block) : Block := ⟨c*x.data,c.natAbs*x.bound⟩

def Block.check (k n : ℕ) (x : Block) :=
  decide (x.bound < bias k) && passes k n x.data

def Represents (k n : ℕ) (x : Block) (f : ℕ → ℤ) :=
  x.data = encode k n f ∧ ∀ i < n, |f i| ≤ (x.bound : ℤ)

variable {k n : ℕ} {x y : Block} {f g : ℕ → ℤ}

namespace Represents

theorem zero (k n : ℕ) : Represents k n ⟨0,0⟩ (fun _ => 0) := by
  simp [Represents,encode]

theorem column {u : ℕ → ℕ} {b : ℕ} (h : ∀ i < n, u i ≤ b) (k : ℕ) :
    Represents k n ⟨pack k u n,b⟩ (fun i => u i) := by
  refine ⟨pack_eq ..,fun i hi => ?_⟩
  rw [abs_of_nonneg (Int.natCast_nonneg _)]
  exact_mod_cast h i hi

theorem plus (a : Represents k n x f) (b : Represents k n y g) :
    Represents k n (x.plus y) (fun i => f i + g i) := by
  constructor
  · simp only [Block.plus,a.1,b.1,encode,mul_add,sum_add_distrib]
  intro i hi
  rw [Block.plus,Nat.cast_add]
  exact (abs_add_le _ _).trans (add_le_add (a.2 i hi) (b.2 i hi))

theorem minus (a : Represents k n x f) (b : Represents k n y g) :
    Represents k n (x.minus y) (fun i => f i - g i) := by
  constructor
  · simp only [Block.minus,a.1,b.1,encode,mul_sub,sum_sub_distrib]
  intro i hi
  rw [Block.minus,Nat.cast_add]
  exact (abs_sub _ _).trans (add_le_add (a.2 i hi) (b.2 i hi))

theorem times (c : ℤ) (a : Represents k n x f) :
    Represents k n (x.times c) (fun i => c * f i) := by
  constructor
  · simp only [Block.times,a.1,encode,mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  intro i hi
  rw [Block.times,Nat.cast_mul,Int.natCast_natAbs,abs_mul]
  exact mul_le_mul_of_nonneg_left (a.2 i hi) (abs_nonneg _)

theorem result (a : Represents k n x f) (t : x.check k n = true) :
    ∀ i < n, 0 ≤ f i := by
  simp only [Block.check,Bool.and_eq_true,decide_eq_true_eq,a.1] at t
  exact fun _ hi => sound (fun j hj => (a.2 j hj).trans_lt (Int.ofNat_lt.mpr t.1)) t.2 hi

end Represents

section
variable {α : Type}

def dot (v : α → Block) : List (α × ℤ) → Block
  | [] => ⟨0,0⟩
  | (i,c)::s => ((v i).times c).plus (dot v s)

def linear (m : α → ℕ → ℤ) (s : List (α × ℤ)) (i : ℕ) :=
  (s.map fun a => a.2 * m a.1 i).sum

theorem dot_spec {v : α → Block} {m : α → ℕ → ℤ}
    (a : ∀ j, Represents k n (v j) (m j)) (s : List (α × ℤ)) :
    Represents k n (dot v s) (linear m s) := by
  induction s with
  | nil => exact Represents.zero k n
  | cons t s ih =>
    obtain ⟨j,c⟩ := t
    exact ((a j).times c).plus ih

theorem dot_test {v : α → Block} {m : α → ℕ → ℤ}
    (a : ∀ j, Represents k n (v j) (m j)) {s : List (α × ℤ)}
    (h : (dot v s).check k n = true) : ∀ i < n, 0 ≤ linear m s i :=
  (dot_spec a s).result h

end

end HP3D.Wide
