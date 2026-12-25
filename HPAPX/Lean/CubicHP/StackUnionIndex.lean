module

public import CubicHP.StackUnionSizes

/-! The exact edge bijection of the union in both directions. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Unions

open Ratios Threshold
variable {U : Type} {k : U → Factor} {x : U → Tape} {J r : Factor → ℕ}
    {s : ∀ u, Fin (J (k u)) → ℕ}
    {G : ∀ u i, Graph (s u i)}
    {i : ∀ u, Fin (J (k u))} {c : ∀ u, Fin (count (r (k u)) (s u) (i u))}
    {e : ∀ u, Fin (s u (i u))}

def address {m b : ℕ} {w : Fin m → ℕ} (j : Fin m) (a : Fin (count b w j))
    (d : Fin (w j)) : Σ i, Fin (weight b w i) :=
  ⟨j,finProdFinEquiv (a,d)⟩

theorem address_eq {m b : ℕ} {w : Fin m → ℕ} (j : Fin m) (a : Fin (count b w j))
    (d : Fin (w j)) :
    serial b w ⟨⟨j,a⟩,d⟩ = finSigmaFinEquiv (address j a d) := rfl

theorem Sizes.index (a : Sizes k x J r s)
    (h : Count k x (fun u => (i u).val))
    (t : Count k x (fun u => (c u).val)) (b : Count k x (fun u => (e u).val)) :
    Count k x (fun u => (serial (r (k u)) (s u) ⟨⟨i u,c u⟩,e u⟩).val) :=
  a.weights.rank (e := fun u => address (i u) (c u) (e u)) h
    (Count.make_pair (i := c) (j := e) t b (a.rows.get i h))

theorem Sizes.invert (a : Sizes k x J r s)
    (b : Count k x (fun u => (serial (r (k u)) (s u) ⟨⟨i u,c u⟩,e u⟩).val)) :
    Count k x (fun u => (i u).val) ∧ Count k x (fun u => (c u).val) ∧
    Count k x (fun u => (e u).val) := by
  obtain ⟨h,t⟩ := a.weights.split (e := fun u => address (i u) (c u) (e u)) b
  have d := Count.split_pair (i := fun u => finProdFinEquiv (c u,e u)) t (a.rows.get i h)
  simp only [Equiv.symm_apply_apply] at d
  exact ⟨h,d⟩

end CubicHP.Machine.Stack.Unions
