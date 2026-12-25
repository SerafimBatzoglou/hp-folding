module

public import CubicHP.StackLengthFlag

/-! Compute the exact source candidate from any compiled assignment, without feasibility or uniqueness assumptions. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open BinarySource Clause Amplify NPComplete.CookLevin

theorem split_bits {n : ℕ} (a : Assignment (bits n)) :
    binary (List.ofFn a) = binary (Machine.payload a) ++
      binary (List.ofFn (fun i : Fin (n+1) => a (finSumFinEquiv (.inr i)))) := by
  have eq := congrArg binary (List.ofFn_add (n := n) (m := n+1) (f := a))
  unfold binary at eq
  rw [List.map_append] at eq
  exact eq

variable {U R : Type} {k : U → R} {x : U → Tape} {n : U → ℕ}

theorem Fast.extract {a : ∀ u, Assignment (bits (n u))}
    (h : Fast k x (fun u => binary (List.ofFn (a u)))) (c : Count k x n) :
    Fast k x (fun u => binary (BinarySource.extract (n u) (a u))) := by
  let flags := fun u (i : Fin (n u+1)) => a u (finSumFinEquiv (.inr i))
  have l (u : U) : (binary (Machine.payload (a u))).length = n u := by
    simp [Machine.payload]
  have y : Fast k x (fun u => binary (List.ofFn (flags u))) := by
    apply (h.discard c).congr
    intro u
    rw [split_bits]
    have eq := List.drop_left (l₁ := binary (Machine.payload (a u))) (l₂ := binary (List.ofFn (flags u)))
    rw [l] at eq
    exact eq
  apply (h.take y.firstIndex).congr
  intro u
  rw [chosen,split_bits,List.take_append_of_le_length (by rw [l]; exact Nat.le_of_lt_succ (Fin.isLt _))]
  exact (List.map_take (f := finTwoEquiv) (l := Machine.payload (a u))).symm

theorem Fast.from_compiled {p : ∀ u, Circuit (bits (n u))}
    {b : ∀ u, (p u).compile.problem.State} (c : Count k x n)
    (g : Count k x (fun u => (p u).gates)) (y : Fast k x (fun u => binary (List.ofFn (b u)))) :
    Fast k x (fun u => binary (BinarySource.extract (n u) ((p u).compile.values (b u)))) := by
  apply Fast.extract (a := fun u => (p u).compile.values (b u)) _ c
  apply (y.discard g).congr
  intro u
  exact Layout.projected ⟨⟨_,p u⟩,b u⟩

abbrev Packed := (n : ℕ) × Assignment (bits n)
def packedBits (p : Packed) := pairBits (unary p.1) (binary (List.ofFn p.2))

theorem unpad_machine : Poly packedBits binary (fun p => BinarySource.extract p.1 p.2) := by
  apply Fast.poly ()
  have h := Fast.refl (fun _ => ()) packedBits
  exact Fast.extract (n := fun p : Packed => p.1) (a := fun p => p.2) h.second h.first

end CubicHP.Machine.Stack
