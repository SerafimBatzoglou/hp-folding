module

public import CubicHP.StackUnionTable

/-! Restrict an arbitrary triangle vector to an arbitrary copy, including invalid global masks. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Unions

open Ratios Threshold
variable {U : Type} {k : U → Factor} {x : U → Tape} {J r : Factor → ℕ}
    {s : ∀ u, Fin (J (k u)) → ℕ}
    {G : ∀ u i, Graph (s u i)}
    {i : ∀ u, Fin (J (k u))} {c : ∀ u, Fin (count (r (k u)) (s u) (i u))}
    {e : ∀ u, Fin (s u (i u))}

variable {p : ∀ u, Finset (EdgeTriple (Threshold.total (r (k u)) (s u)))}

theorem Sizes.query (a : Sizes k x J r s)
    (h : Count k x (fun u => (i u).val)) (t : Count k x (fun u => (c u).val))
    (m : Fast k x (fun u => Graphs.triangles (p u)))
    {v : ∀ u, EdgeTriple (s u (i u))}
    (b : Count k x (Games.atIndex (fun u => Graphs.order (s u (i u))) v)) :
    Fast k x (fun u => [decide (v u ∈ unpack (r (k u)) (G u) (p u) (i u) (c u))]) := by
  obtain ⟨d,f,g⟩ := Graphs.split (e := v) (a.rows.get i h) b
  let y := fun u => (combine (r (k u)) (G u)).lift ⟨i u,c u⟩ (v u)
  apply (Graphs.member (p := p) (e := y) a.total m
    (a.index (i := i) (c := c) (e := fun u => (v u).1) h t d)
    (a.index (i := i) (c := c) (e := fun u => (v u).2.1) h t f)
    (a.index (i := i) (c := c) (e := fun u => (v u).2.2) h t g)).congr
  intro u
  simp only [unpack,Bundle.mem_restrict,y]

theorem Sizes.project (a : Sizes k x J r s)
    (h : Count k x (fun u => (i u).val)) (t : Count k x (fun u => (c u).val))
    (m : Fast k x (fun u => Graphs.triangles (p u))) :
    Fast k x (fun u => Graphs.triangles (unpack (r (k u)) (G u) (p u) (i u) (c u))) := by
  have l := a.rows.get i h
  apply Fast.tabulateSet (v := fun u => Graphs.order (s u (i u))) (l.mul (l.mul l))
  intro W f z j src idx
  exact (a.take f src).query (G := fun w => G (f w)) (i := fun w => i (f w))
    (c := fun w => c (f w)) (p := fun w => p (f w)) (v := j)
    (src.trans (h.pull f)) (src.trans (t.pull f)) (src.trans (m.pull f)) idx

end CubicHP.Machine.Stack.Unions
