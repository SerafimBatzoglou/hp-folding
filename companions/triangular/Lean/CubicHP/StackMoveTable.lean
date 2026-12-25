module

public import CubicHP.StackLocate

/-! Materialize a variable-size family of permutations as a table of unary images. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Expander

open Mix Amplify
variable {U R B : Type} {k : U → R} {x : U → Tape}
    {n : U → ℕ} {D : ℕ} {G : ∀ u, Moves (Fin (n u)) B}

def rows (b : Numbering B) {N : ℕ} (f : Moves (Fin N) B) :=
  List.ofFn (fun i : Fin (N*b.n) => let z := finProdFinEquiv.symm i
    unary (f (b.idx.symm z.2) z.1).val)

def Stored (k : U → R) (x : U → Tape) (b : Numbering B) {n : U → ℕ}
    (G : ∀ u, Moves (Fin (n u)) B) := Table k x (fun u => rows b (G u))

variable {b : Numbering B}

theorem Stored.get (t : Stored k x b G) {p : ∀ u, Fin (n u)}
    (i : Count k x (fun u => (p u).val)) (a : B) :
    Count k x (fun u => (G u a (p u)).val) := by
  let j := fun u => finProdFinEquiv (p u,b.idx a)
  have l : Count k x (fun u => (j u).val) :=
    (Count.const _ _ (b.idx a).val).add ((Count.const _ _ b.n).mul i)
  unfold Stored rows at t
  apply Fast.congr (t.get j l)
  intro u
  simp [j]

theorem Stored.count (t : Stored k x b G) (p : 0 < b.n) : Count k x n := by
  unfold Stored rows at t
  apply (t.ofFn_len.div (.const k x b.n) (fun _ => p)).congr
  intro u
  exact Nat.mul_div_cancel _ p

theorem Stored.build (b : Numbering B) (len : Count k x n)
    (h : ∀ (V : Type) (f : V → U) (z : V → Tape) (p : ∀ v, Fin (n (f v))),
      Fast (fun v => k (f v)) z (fun v => x (f v)) →
      Count (fun v => k (f v)) z (fun v => (p v).val) →
      ∀ a, Count (fun v => k (f v)) z (fun v => (G (f v) a (p v)).val)) :
    Stored k x b G := by
  apply Table.ofFn (len.mul (.const k x b.n))
  intro V f z j src i
  obtain ⟨r,d⟩ := Count.split_fixed b (n := fun v => n (f v)) (i := j) i
  exact d (fun v a => unary (G (f v) a (finProdFinEquiv.symm (j v)).1).val)
    (h _ f z _ src r)

end CubicHP.Machine.Stack.Expander
