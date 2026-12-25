module

public import CubicHP.StackUnionProgram

/-! A single union mask gives the full ordered candidate table for the original approximation problem. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Pins

open NPComplete.CookLevin Amplify Normalize Ratios Threshold BinarySource
variable {T : Task} (A : T.Approximation) (H : Hardware T)

theorem fromTable {U : Type} {k : U → Factor} {x : U → Tape} {J r : Factor → ℕ}
    {s : ∀ u, Fin (J (k u)) → ℕ}
    {G : ∀ u i, Graph (s u i)}
    {D : ∀ u i, Finset (EdgeTriple (s u i)) → Candidate}
    (a : Unions.Family k x J r G) (d : Unions.Decoder k x D)
    {W : Type} (f : W → U) {y : W → Tape}
    (p : ∀ w, Finset (EdgeTriple (Threshold.total (r (k (f w))) (s (f w)))))
    (h : Fast (fun w => k (f w)) y (fun w => x (f w)))
    (m : Fast (fun w => k (f w)) y (fun w => Graphs.triangles (p w))) :
    Table (fun w => k (f w)) y
      (fun w => (Unions.collect (r (k (f w))) (G (f w)) (D (f w)) (p w)).map binary) := by
  refine (a.sizes.take f h).collect (G := fun u => G (f u))
    (D := fun u => D (f u)) (p := p) ?_ m
  intro V g z j q src idx m'
  exact d V (f ∘ g) z j q (src.trans (h.pull g)) idx m'

def answersFor (z : Factor × T.Input)
    (p : Finset (EdgeTriple (combined A H z.1 z.2).n)) :=
  Unions.collect (radius A z.1) (components A H z) (retrieveAt A H z) p

abbrev UnionInput := (z : Factor × T.Input) × Finset (EdgeTriple (combined A H z.1 z.2).n)

def unionBits (u : UnionInput A H) :=
  pairBits (given T.enc u.1) (Graphs.triangles u.2)

theorem answers_fast : Table (fun u => u.1.1) (unionBits A H)
    (fun u => (answersFor A H u.1 u.2).map binary) := by
  have b := Fast.refl (fun u => u.1.1) (unionBits A H)
  exact fromTable (family A H) (component_decoder A H) (W := UnionInput A H)
    (fun u => u.1) (fun u => u.2) b.first b.second

theorem answers_indexed : Indexed (fun u => u.1.1) (unionBits A H)
    (fun u => answersFor A H u.1 u.2) := (answers_fast A H).indexed

include A in
theorem union_source :
    ∃ D : Hardware T,
      Computes (given T.enc) Graphs.encode (fun z => combined A D z.1 z.2) ∧
      (∀ r, Poly T.enc Graphs.encode (combined A D r)) ∧
      Table (fun u => u.1.1) (unionBits A D)
        (fun u => (answersFor A D u.1 u.2).map binary) ∧
      Indexed (fun u => u.1.1) (unionBits A D) (fun u => answersFor A D u.1 u.2) := by
  obtain ⟨D⟩ := hardware A
  exact ⟨D,combined_uniform A D,combined_poly A D,answers_fast A D,answers_indexed A D⟩

end CubicHP.Machine.Stack.Pins
