module

public import CubicHP.StackSource

/-! Unary measurements with size certificates and parameter-only bounds. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open NPComplete.CookLevin Polynomial

def unary (n : ℕ) : Tape := List.replicate n true

@[simp] theorem unary_length (n : ℕ) : (unary n).length = n := List.length_replicate
@[simp] theorem unary_zero : unary 0 = [] := rfl
@[simp] theorem unary_succ (n : ℕ) : unary (n+1) = true :: unary n := List.replicate_succ
theorem unary_add (m n : ℕ) : unary (m+n) = unary m ++ unary n := List.replicate_add _ _ _

def Count {U R : Type} (k : U → R) (x : U → Tape) (n : U → ℕ) :=
  Fast k x (fun u => unary (n u))

variable {U R V : Type} {k : U → R} {x : U → Tape} {n m : U → ℕ}

namespace Count

theorem const (k : U → R) (x : U → Tape) (b : ℕ) :
    Count k x (fun _ => b) := Fast.const k x _

theorem pull (h : Count k x n) (g : V → U) :
    Count (fun v => k (g v)) (fun v => x (g v)) (fun v => n (g v)) :=
  Fast.pull h g

theorem congr (h : Count k x n) (e : ∀ u, n u = m u) : Count k x m := funext e ▸ h

theorem bound (h : Count k x n) : Bounds k x n := by
  simpa only [unary_length] using Fast.size h

theorem succ (h : Count k x n) : Count k x (fun u => n u + 1) :=
  Fast.congr ((Fast.const k x [true]).append h) fun u => (unary_succ (n u)).symm

theorem pred (h : Count k x n) : Count k x (fun u => n u - 1) := by
  apply Fast.congr (Fast.tail h)
  intro u
  dsimp only
  cases n u <;> rfl

theorem add (a : Count k x n) (b : Count k x m) : Count k x (fun u => n u + m u) :=
  Fast.congr (Fast.append a b) fun u => (unary_add (n u) (m u)).symm

theorem pos (a : Count k x n) : Fast k x (fun u => [decide (0 < n u)]) := by
  apply (Fast.inspect a Option.isSome).congr
  intro u
  cases n u <;> simp

theorem len {z : U → Tape} (a : Fast k x z) : Count k x (fun u => (z u).length) := by
  apply (a.map (fun _ => true)).congr
  intro u
  simp [unary]

theorem of_key (k : U → R) (x : U → Tape) (m : R → ℕ) :
    Bounds k x (fun u => m (k u)) := by
  intro r
  exact ⟨C (m r),fun u e => by rw [eval_C]; exact le_of_eq (congrArg m e)⟩

end Count

end CubicHP.Machine.Stack
