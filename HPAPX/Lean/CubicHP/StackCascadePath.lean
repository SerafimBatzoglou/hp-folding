module

public import CubicHP.StackRootBits

/-! Follow one requested leaf through the mixed-radix expansion of the original cascade. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Coding

open CubicHP.Code
variable {r : ℕ}

def digit (r i j : ℕ) : Fin (ports r i) :=
  ⟨(j / span r i) % ports r i,Nat.mod_lt _ (Nat.two_pow_pos _)⟩

def source (r i n : ℕ) (j : Fin (count r i n)) : Fin n :=
  ⟨j.val / span r i,(Nat.div_lt_iff_lt_mul (span_pos r i)).mpr
    (by rw [← count_eq]; exact j.isLt)⟩

theorem split_source (r i n : ℕ) (j : Fin (count r (i+1) n)) :
    finProdFinEquiv.symm (source r i (n*ports r i) j) =
      (source r (i+1) n j,digit r i j.val) := by
  apply Prod.ext
  · apply Fin.ext
    change (j.val / span r i) / ports r i = j.val / span r (i+1)
    rw [Nat.div_div_eq_div_mul,span,Nat.mul_comm]
  · rfl

def leaf (γ : Family r) (j : ℕ) : (i : ℕ) → Alphabet r i → Alphabet r 0
  | 0, v => v
  | i+1, v => leaf γ j i (γ i (v,digit r i j))

theorem same (γ : Family r) (i n : ℕ) (a : Vertex → Name n (CubicHP.Code.bits r i))
    (v : Vertex) (j : Fin (count r i n)) :
    cascade γ i n a v j = leaf γ j.val i (a v (source r i n j)) := by
  induction i generalizing n with
  | zero =>
    have e : source r 0 n j = j := Fin.ext (Nat.div_one _)
    rw [e]; rfl
  | succ i ih =>
    refine (ih _ (grow a (γ i)) j).trans ?_
    simp only [grow,split_source r i n j,leaf]
    rfl

theorem name_eq {g : ℕ} (G : Graph g) (γ : Family r) (v : Vertex)
    (j : Fin (packets r g)) :
    G.names γ v j = leaf γ j.val (height r g) (G.label r v) :=
  same γ _ 1 (fun v _ => G.label r v) v j

end CubicHP.Machine.Stack.Coding
