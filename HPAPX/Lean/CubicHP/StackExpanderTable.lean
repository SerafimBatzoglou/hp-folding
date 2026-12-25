module

public import CubicHP.StackGrowTable

/-! Build all graph levels by bounded iteration, keeping a polynomial bound on every table. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Expander

open Mix Amplify
variable {U R B : Type} {k : U → R} {x : U → Tape}
    {n : U → ℕ} {D : ℕ} {G : ∀ u, Moves (Fin (n u)) B}
variable {A : Type} (H : Moves B A) (digits : B ≃ Fin D) (pack : B ≃ (A × A) × (A × A))
  {j : U → ℕ}


def tableRoom (D m : ℕ) := 2*(m*D)+1+(m*D)*(2*m+1)

theorem size {N m : ℕ} (h : N ≤ m) (b : Numbering B) (G : Moves (Fin N) B) :
    (tableBits (rows b G)).length ≤ tableRoom b.n m := by
  have a : (rows b G).length = N*b.n := List.length_ofFn
  have t := records_bound (rows b G) m (by
    intro w e
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp e
    rw [unary_length]
    exact (Fin.isLt _).le.trans h)
  rw [table_length,tableRoom]
  have u : (rows b G).length ≤ m*b.n := a.le.trans (Nat.mul_le_mul_right _ h)
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 u) _)
    (t.trans (Nat.mul_le_mul_right _ u))

theorem build (pos : 0 < D) (e : Count k x j) (m : Count k x (fun u => D^j u)) :
    Stored k x ⟨D,digits⟩ (fun u => tower H digits pack (j u)) := by
  let r := fun (i : ℕ) => tableBits (rows ⟨D,digits⟩ (tower H digits pack i))
  let s := fun (_ : U) i => r i
  let num := m.mul (.const k x D)
  have room : Count k x (fun u => tableRoom D (D^j u)) :=
    (((Count.const k x 2).mul num).succ).add (num.mul (((Count.const k x 2).mul m).succ))
  have b : RangeBound k x j s := by
    intro key
    obtain ⟨P,h⟩ := room.bound key
    refine ⟨P,fun u eq i le => ?_⟩
    exact (size (Nat.pow_le_pow_right pos le) ⟨D,digits⟩ (tower H digits pack i)).trans (h u eq)
  apply Fast.fold (a := s) e (Fast.const k x (r 0)) b
  exact grow_table H digits pack (j := fun v : Visit j => v.2.val) pos
    (Advance.state k x j s)

theorem covering {p : U → ℕ} (base : 1 < D) (c : Count k x p) (pos : ∀ u, 0 < p u) :
    Stored k x ⟨D,digits⟩ (fun u => tower H digits pack (Nat.clog D (p u))) :=
  build H digits pack (Nat.zero_lt_of_lt base) (c.logUp (.const k x D) (fun _ => base))
    (c.cover (.const k x D) (fun _ => base) pos)

end CubicHP.Machine.Stack.Expander
