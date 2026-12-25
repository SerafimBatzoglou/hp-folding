module

public import SquareHP.DeletionFold

/-! Nested right folds reproduce the greedy sweep over ordered pairs, including loops. -/
@[expose] public section
namespace SquareHP.Binary.IO.Deletion
open CubicHP.Machine CubicHP.Machine.Stack Sweep
variable {U R : Type} {k : U → R} {x : U → Tape}

def row (ok : ℕ → ℕ → Prop) [∀ i j, Decidable (ok i j)] (n : ℕ) : Step :=
  fun i D => (List.range n).foldr (fun j => add ok (i,j)) D

theorem rows (ok : ℕ → ℕ → Prop) [∀ i j, Decidable (ok i j)] (n : ℕ) (l : List ℕ) :
    l.foldr (row ok n) ∅ = scan ok (l ×ˢ List.range n) := by
  unfold scan
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldr_cons,ih,List.product_cons,List.foldr_append,List.foldr_map]
    rfl

variable {n : U → ℕ} {ok : U → ℕ → ℕ → Prop} [∀ u i j, Decidable (ok u i j)]

theorem scan_fast (a : Count k x n) (pos : ∀ u, 0 < n u)
    (t : ∀ (V : Type) (g : V → U) (z : V → Tape) (i j : V → ℕ),
      Fast (fun v => k (g v)) z (fun v => x (g v)) → Count (fun v => k (g v)) z i →
      Count (fun v => k (g v)) z j →
      Fast (fun v => k (g v)) z (fun v => [decide (ok (g v) (i v) (j v))])) :
    TestsSet k x (fun u => scan (ok u) (pairs (n u))) := by
  apply maskTests a
  · simp only [pairs,← rows]
    apply rightFold a pos (fun u => row (ok u) (n u)) (emptyMask a)
    intro V g z i E src idx hi base
    apply rightFold (liftN a g src) (fun v => pos (g v))
      (fun v j => add (ok (g v)) (i v,j)) base
    intro W h z' j D src' idy hj state
    have c := src'.trans (src.pull h)
    have p := liftN idx h src'
    exact updateMask (ok := fun w => ok (g (h w))) (liftN a (g ∘ h) c) state p idy
      (fun w => hi (h w)) hj (t W (g ∘ h) z' _ _ c p idy)
  intro u
  apply Sweep.subset
  rintro ⟨i,j⟩ b
  obtain ⟨l,r⟩ := mem_pairs.mp b
  exact ⟨Finset.mem_range.mpr l,Finset.mem_range.mpr r⟩

end SquareHP.Binary.IO.Deletion
