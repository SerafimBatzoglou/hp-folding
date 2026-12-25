module

public import CubicHP.StackPatchSelected

/-! Polynomial-time glued graph construction and total selection, with the manuscript's matching guarantees. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Patches

open NPComplete.CookLevin Patch

structure Instance where
  data : Triples.Data
  cover : Covered data.atRow

def input (s : Instance) := Triples.encode s.data
def output (s : Instance) := Graphs.make s.data s.cover

abbrev Selection (d : Triples.Data) := Pack d.count d.side
abbrev Query := (d : Triples.Data) × Selection d
def decode (q : Query) := selected q.1.atRow q.2
def queryBits (q : Query) := pairBits (Triples.encode q.1) (Graphs.triangles q.2)
def answerBits (q : Query) := marks (decode q)

theorem generate : Poly input Graphs.encode output := by
  have t : Triples.Emits (fun _ => ()) input Instance.data := Fast.refl _ _
  exact Fast.poly () (Graphs.emit Instance.cover t)

theorem parse : Poly queryBits id answerBits := by
  apply Fast.poly ()
  have t := Fast.refl (fun _ => ()) queryBits
  have a : Triples.Emits (fun _ => ()) queryBits Sigma.fst := t.first
  have b : Fast (fun _ => ()) queryBits (fun q => Graphs.triangles q.2) := t.second
  exact choose (U := Query) (d := fun q => q.1) (p := fun q => q.2) a b

def Guarantees {p n : ℕ} (S : Patch.System p n) (C : Covered S) :=
  (Patch.graph C).degreeBound 36 ∧ Patch.count p n 27 ≤ 168*n ∧
    (∀ m : Finset (Fin p), Matching S m → m.card = n → Threshold.Perfect (Patch.graph C)) ∧
    ∀ q : Pack p n, (Patch.graph C).Packing q →
      Matching S (selected S q) ∧ n - (selected S q).card ≤ 4*(Patch.count p n 27 - q.card)

theorem guarantees {p n : ℕ} {S : Patch.System p n} (C : Covered S) (h : Patch.Bounded S) :
    Guarantees S C :=
  ⟨Patch.degree C h,Patch.graph_size h,fun _ => Patch.perfect C,
    fun _ t => ⟨Patch.matching t,Patch.matching_loss t⟩⟩

theorem reduction :
    Poly input Graphs.encode output ∧ Poly queryBits id answerBits ∧
    ∀ s : Instance, Patch.Bounded s.data.atRow → Guarantees s.data.atRow s.cover :=
  ⟨generate,parse,fun s => guarantees s.cover⟩

end CubicHP.Machine.Stack.Patches
