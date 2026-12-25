module

public import FccHP.NormalizeRounding

/-! Use two positions per relation and equal-sized bundles for the designated inputs. -/
@[expose] public section
namespace FccHP.Normalize
open Expander Mix Power
variable {V X I A : Type} {m n N r D : ℕ}

structure Source (V A : Type) (m N : ℕ) where
  graph : Table.Network V (Fin m) A
  atInput : Fin N → V
  read : Fin N → A → Table.Bit

def reps (m N : ℕ) := m/N + 1
def marks (m N : ℕ) := N*reps m N
def count (m N : ℕ) := m*2 + marks m N

theorem size_mark (pos : 0 < N) (le : N ≤ m) :
    m ≤ marks m N ∧ marks m N ≤ 2*m := by
  unfold marks reps
  rw [Nat.mul_add,Nat.mul_one]
  have h := Nat.mod_add_div m N
  have k := Nat.mod_lt m pos
  omega

theorem size_count (pos : 0 < N) (le : N ≤ m) :
    3*m ≤ count m N ∧ count m N ≤ 4*m := by
  obtain ⟨a,b⟩ := size_mark pos le
  unfold count
  omega

abbrev Copy (m N : ℕ) := Fin (count m N)
abbrev Marker (m N : ℕ) := Fin N × Fin (reps m N)
abbrev Position (m N : ℕ) := (Fin m × Bool) ⊕ Marker m N

def idx (m N : ℕ) : Position m N ≃ Copy m N :=
  let p := ((Equiv.refl (Fin m)).prodCongr finTwoEquiv.symm).trans finProdFinEquiv
  (p.sumCongr finProdFinEquiv).trans finSumFinEquiv

def head (i : Fin m) : Copy m N := idx m N (.inl (i,false))
def tail (i : Fin m) : Copy m N := idx m N (.inl (i,true))
def reserved (k : Marker m N) : Copy m N := idx m N (.inr k)

theorem reserved_inj : Function.Injective (reserved (m := m) (N := N)) :=
  fun _ _ h => Sum.inr.inj ((idx m N).injective h)

def swapSide : Equiv.Perm (Position m N) :=
  (Equiv.refl (Fin m)).prodCongr (Equiv.swap false true) |>.sumCongr (Equiv.refl _)

def swap (m N : ℕ) := (idx m N).permCongr swapSide

theorem swap_head (i : Fin m) : swap m N (head i) = tail i := by
  rw [head,swap,Equiv.permCongr_apply,Equiv.symm_apply_apply]; rfl

variable (S : Source V A m N)

def owner (x : Copy m N) : V :=
  match (idx m N).symm x with
  | .inl (i,false) => S.graph.left i
  | .inl (i,true) => S.graph.right i
  | .inr k => S.atInput k.1

theorem head_owner (i : Fin m) : owner S (head i) = S.graph.left i := by simp [owner,head]
theorem tail_owner (i : Fin m) : owner S (tail i) = S.graph.right i := by simp [owner,tail]
theorem input_owner (k : Marker m N) : owner S (reserved k) = S.atInput k.1 := by
  simp [owner,reserved]

end FccHP.Normalize
