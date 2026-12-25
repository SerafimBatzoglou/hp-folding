module

public import CubicHP.StackCeiling

/-! Uniform size and runtime bounds for serializing ternary systems along a bounded iteration. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open NPComplete.CookLevin Amplify

theorem test_size (p : Problem) (i : Fin p.rows) :
    (testBits p i).length ≤ 6*p.vars + 11 := by
  have a := (p.data.address i 0).isLt
  have b := (p.data.address i 1).isLt
  have c := (p.data.address i 2).isLt
  simp only [testBits,patternBits,pairBits_length,unary_length,List.length_ofFn]
  omega

def room (n : ℕ) := 2*n+1+(2*n+1+n*(2*(6*n+11)+1))

theorem problem_size (p : Problem) {n : ℕ} (v : p.vars ≤ n) (r : p.rows ≤ n) :
    (problemBits p).length ≤ room n := by
  have b := records_bound (List.ofFn (testBits p)) (6*n+11) (by
    intro a h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact (test_size p i).trans (by omega))
  rw [List.length_ofFn] at b
  have := b.trans (Nat.mul_le_mul_right _ r)
  simp only [problemBits,tableBits,pairBits_length,unary_length,List.length_ofFn,room]
  omega

variable {U R : Type} {k : U → R} {x : U → Tape} {n : U → ℕ}

theorem Count.room (h : Count k x n) : Count k x (fun u => Stack.room (n u)) := by
  have head := ((Count.const k x 2).mul h).succ
  have row := ((Count.const k x 6).mul h).add (.const k x 11)
  exact head.add (head.add (h.mul (((Count.const k x 2).mul row).succ)))

end CubicHP.Machine.Stack
