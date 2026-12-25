module

public import CubicHP.StackUnionFamily

/-! Write all three edge tables with exactly the vertex labels produced by Threshold.combine. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Unions

open Ratios Threshold
variable {U : Type} {k : U → Factor} {x : U → Tape} {J r : Factor → ℕ}
    {s : ∀ u, Fin (J (k u)) → ℕ}
    {G : ∀ u i, Graph (s u i)}
    {i : ∀ u, Fin (J (k u))} {c : ∀ u, Fin (count (r (k u)) (s u) (i u))}
    {e : ∀ u, Fin (s u (i u))}

open Patches

theorem markPair {p : U → ℕ × ℕ} (j q : U → ℕ)
    (h : Count k x j) (t : Count k x q)
    (v : Fast k x (fun u => pairBitsOf (p u))) :
    Fast k x (fun u => pairBitsOf (Nat.pair (Nat.pair (j u) (q u)) (p u).1,
      Nat.pair (Nat.pair (j u) (q u)) (p u).2)) := by
  have a := h.pairNat t
  exact Fast.pair (a.pairNat (m := fun u => (p u).1) v.first)
    (a.pairNat (m := fun u => (p u).2) v.second)

theorem Family.row (a : Family k x J r G)
    (b : Count k x (fun u => (serial (r (k u)) (s u) ⟨⟨i u,c u⟩,e u⟩).val)) :
    Fast k x (fun u => Graphs.row (combine (r (k u)) (G u)).union
      (serial (r (k u)) (s u) ⟨⟨i u,c u⟩,e u⟩)) := by
  obtain ⟨h,t,z⟩ := a.sizes.invert (i := i) (c := c) (e := e) b
  have g := a.atGraph (i := i) h
  have readAB := markPair (p := fun u => (G u (i u)).ab (e u)) _ _ h t (g.ab (i := e) z)
  have readBC := markPair (p := fun u => (G u (i u)).bc (e u)) _ _ h t (g.bc (i := e) z)
  have readAC := markPair (p := fun u => (G u (i u)).ac (e u)) _ _ h t (g.ac (i := e) z)
  change Fast k x (fun u => Graphs.row (combine (r (k u)) (G u)).union
    ((combine (r (k u)) (G u)).edge ⟨i u,c u⟩ (e u)))
  simp only [Graphs.row,Bundle.union,Bundle.ends_edge]
  exact readAB.pair (readBC.pair readAC)

theorem Family.emit (a : Family k x J r G) :
    Graphs.Emits k x (fun u => graph (r (k u)) (G u)) := by
  apply Table.ofFn a.sizes.total
  intro W f z j src idx
  have d := a.take f src
  let e := fun w => (serial (r (k (f w))) (s (f w))).symm (j w)
  have eq (w : W) := (serial (r (k (f w))) (s (f w))).apply_symm_apply (j w)
  have h := d.row (i := fun w => (e w).1.1) (c := fun w => (e w).1.2)
    (e := fun w => (e w).2) (idx.congr fun w => congrArg Fin.val (eq w).symm)
  exact h.congr fun w => congrArg
    (Graphs.row (combine (r (k (f w))) (G (f w))).union) (eq w)

end CubicHP.Machine.Stack.Unions
