module

public import CubicHP.StackUnionIndex

/-! Read the original family of graph tables and compute all dimensions needed by the union. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Unions

open Ratios Threshold
variable {U : Type} {k : U → Factor} {x : U → Tape} {J r : Factor → ℕ}
    {s : ∀ u, Fin (J (k u)) → ℕ}
    {G : ∀ u i, Graph (s u i)}
    {i : ∀ u, Fin (J (k u))} {c : ∀ u, Fin (count (r (k u)) (s u) (i u))}
    {e : ∀ u, Fin (s u (i u))}

structure Family (k : U → Factor) (x : U → Tape) (J r : Factor → ℕ)
    {s : ∀ u, Fin (J (k u)) → ℕ} (G : ∀ u i, Graph (s u i)) : Prop where
  sizes : Sizes k x J r s
  tables : Table k x (fun u => List.ofFn fun j => Graphs.encode ⟨s u j,G u j⟩)

theorem family (a : Count k x (fun u => r (k u))) (b : ∀ t, 0 < r t)
    (p : ∀ u j, 0 < s u j)
    (h : Table k x (fun u => List.ofFn fun j => Graphs.encode ⟨s u j,G u j⟩)) :
    Family k x J r G := by
  refine ⟨⟨a,b,?_,p⟩,h⟩
  apply Table.ofFn h.ofFn_len
  intro W f z j src idx
  have t : Graphs.Emits _ _ (fun w => ⟨s (f w) (j w),G (f w) (j w)⟩) :=
    (Table.trans src (h.pull f)).get j idx
  exact t.len

theorem Family.take {W : Type} (a : Family k x J r G) {z : W → Tape} (f : W → U)
    (h : Fast (fun w => k (f w)) z (fun w => x (f w))) :
    Family (fun w => k (f w)) z J r (fun w => G (f w)) :=
  ⟨a.sizes.take f h,Table.trans h (a.tables.pull f)⟩

theorem Family.atGraph (a : Family k x J r G) (h : Count k x (fun u => (i u).val)) :
    Graphs.Emits k x (fun u => ⟨s u (i u),G u (i u)⟩) := a.tables.get i h

def graph {m : ℕ} {w : Fin m → ℕ} (b : ℕ) (L : ∀ i, Graph (w i)) : Graphs.Data :=
  ⟨total b w,(combine b L).union⟩

end CubicHP.Machine.Stack.Unions
