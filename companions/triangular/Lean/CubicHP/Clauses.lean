module

public import CubicHP.MatchingSource

/-! Bounded three-literal clauses with indexed occurrence positions.
    A sign is the Boolean value satisfying that literal. The permutation
    gives one cycle on the occurrences of each variable. -/
@[expose] public section
namespace CubicHP.Clause

abbrev Occ (l : ℕ) := Fin l × Fin 3
abbrev Bit := Fin 2
abbrev Assignment (m : ℕ) := Fin m → Bit

structure Formula (l m : ℕ) where
  var : Occ l → Fin m
  sign : Occ l → Bit

variable {l m : ℕ} (F : Formula l m)

structure Cycle where
  next : Equiv.Perm (Occ l)
  same : ∀ i, F.var (next i) = F.var i
  orbit : ∀ i j, F.var i = F.var j → ∃ k : ℕ, next^[k] i = j

def TrueAt (x : Assignment m) (c : Fin l) := ∃ k, x (F.var (c,k)) = F.sign (c,k)
instance (x : Assignment m) (c : Fin l) : Decidable (TrueAt F x c) := by
  unfold TrueAt
  infer_instance

def failures (x : Assignment m) := Finset.univ.filter (fun c => ¬TrueAt F x c)
def Bounded (B : ℕ) := ∀ v, (Finset.univ.filter (fun i => F.var i = v)).card ≤ B

def neg (b : Bit) : Bit := if b = 0 then 1 else 0
theorem other (b : Bit) : b ≠ neg b := by decide +revert
theorem alternative (a b : Bit) : a ≠ neg b → a = b := by decide +revert
theorem involutive (b : Bit) : neg (neg b) = b := by decide +revert

def fill (j : Bit) : Fin 3 := ⟨j.val+1,by omega⟩
theorem fill_ne (j : Bit) : fill j ≠ 0 := by decide +revert
theorem fill_inj : Function.Injective fill := by
  intro a b h
  exact (show ∀ i j, fill i = fill j → i = j by decide) a b h

end CubicHP.Clause
