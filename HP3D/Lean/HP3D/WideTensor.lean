module

public import HP3D.WideLinear

/-! Multiply two packed integer columns at consecutive strides. Entries are indexed in mixed radix. -/
@[expose] public section
namespace HP3D.Wide
open Finset

namespace Tensor

def cross {α : Type} [Mul α] (n : ℕ) (f g : ℕ → α) (i : ℕ) :=
  f (i%n) * g (i/n)

theorem at_pair {α : Type} [Mul α] (f g : ℕ → α) {n i : ℕ} (hi : i < n) (j : ℕ) :
    cross n f g (n*j+i) = f i * g j := by
  have p : 0 < n := by omega
  rw [cross,add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,
    Nat.add_mul_div_left _ _ p,Nat.div_eq_of_lt hi,zero_add]

theorem blocks {α : Type} [AddCommMonoid α] (n m : ℕ) (f : ℕ → α) :
    ∑ t ∈ range (n*m), f t = ∑ j ∈ range m, ∑ i ∈ range n, f (n*j+i) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]

def space (k s n : ℕ) (f : ℕ → ℤ) :=
  ∑ i ∈ range n, (base k : ℤ)^(s*i)*f i

def Good (k s n : ℕ) (x : Block) (f : ℕ → ℤ) :=
  x.data = space k s n f ∧ ∀ i < n, |f i| ≤ (x.bound : ℤ)

def combine (x y : Block) : Block := ⟨x.data*y.data,x.bound*y.bound⟩

variable {k s n m : ℕ} {f g : ℕ → ℤ} {x y : Block}

theorem Good.mul (a : Good k s n x f) (b : Good k (s*n) m y g) :
    Good k s (n*m) (combine x y) (cross n f g) := by
  constructor
  · simp only [combine,a.1,b.1,space]
    rw [blocks,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [at_pair _ _ (mem_range.mp hi),Nat.mul_add,← Nat.mul_assoc,pow_add]
    ring
  intro t ht
  have p : 0 < n := Nat.pos_of_ne_zero (by intro e; simp [e] at ht)
  have i := a.2 (t%n) (Nat.mod_lt _ p)
  have j := b.2 (t/n) ((Nat.div_lt_iff_lt_mul p).mpr (by rwa [mul_comm]))
  rw [cross,combine,Nat.cast_mul,abs_mul]
  exact mul_le_mul i j (abs_nonneg _) (by positivity)

theorem Good.first (a : Good k 1 n x f) : Represents k n x f :=
  ⟨by simpa only [space,encode,one_mul] using a.1,a.2⟩

def stack (k s : ℕ) (f : ℕ → ℤ) : ℕ → Block
  | 0 => ⟨0,0⟩
  | n+1 =>
    let x := stack k s f n
    ⟨x.data + ((1:ℕ) <<< ((k+1)*(s*n)) : ℕ)*(f n), max x.bound (f n).natAbs⟩

theorem stacked (k s : ℕ) (f : ℕ → ℤ) (n : ℕ) :
    Good k s n (stack k s f n) f := by
  induction n with
  | zero => simp [Good,stack,space]
  | succ n ih =>
    constructor
    · rw [stack]
      simp only [Nat.shiftLeft_eq,one_mul,ih.1,space,sum_range_succ,base,pow_mul,Nat.cast_pow]
    intro i hi
    simp only [stack,Nat.cast_max,Int.natCast_natAbs]
    rcases Nat.lt_or_eq_of_le (show i ≤ n by omega) with e|rfl
    · exact le_max_of_le_left (ih.2 i e)
    exact le_max_right _ _

end Tensor

end HP3D.Wide
