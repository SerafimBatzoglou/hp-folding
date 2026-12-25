module

public import CubicHP.StackHPVerifier

/-! Supply valid folded coordinates to extraction and reject all other binary strings before the graph decoder. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Coded

open Ratios BinarySource NPComplete.CookLevin Amplify

def Extraction (B : ℕ) : Prop :=
  ∀ (U : Type) (k : U → Factor) (x : U → Tape) (d : U → Graphs.Data)
    (f : ∀ u, Fold (word B (k u) (d u))),
    Fast k x (fun u => request (k u)) →
    Graphs.Emits k x d →
    Fast k x (fun u => Walks.letters (word B (k u) (d u))) →
    Walks.Access k x f →
    Fast k x (fun u => Graphs.triangles ((d u).edges.decodeWord (labels B (k u))
      (Threshold.ready (Q threshold) 36 (steps B (k u))).big (f u)))

variable {B : ℕ} {U : Type} {k : U → Factor} {x : U → Tape}
    {d : U → Graphs.Data} {y : U → Candidate}

theorem checked (h : Extraction B)
    (r : Fast k x (fun u => request (k u))) (g : Graphs.Emits k x d)
    (s : Fast k x (fun u => Walks.letters (word B (k u) (d u))))
    (a : Fast k x (fun u => binary (y u))) :
    Fast k x (fun u => optionBits Graphs.triangles (extract B (k u) (d u) (y u))) := by
  let w := fun u => word B (k u) (d u)
  have t := Walks.validate (w := w) a (Walks.word_size s)
  apply t.branch
  · let V := {u // (Direction.decode (w u) (y u)).isSome = true}
    have ok : ∀ v : V, ∃ f, Direction.decode (w v.val) (y v.val) = some f :=
      fun v => Option.isSome_iff_exists.mp v.property
    choose f eq using ok
    have b := Walks.access (a.pull Subtype.val) eq
    have m := h V (fun v => k v.val) (fun v => x v.val) (fun v => d v.val) f
      (r.pull Subtype.val) (Fast.pull g Subtype.val) (s.pull Subtype.val) b
    apply ((Fast.const _ _ [true]).cons m).congr
    intro v
    change _ = optionBits Graphs.triangles (extract B (k v.val) (d v.val) (y v.val))
    unfold extract
    rw [show Direction.decode (word B (k v.val) (d v.val)) (y v.val) = some (f v) from eq v]
    rfl
  · apply (Fast.const _ _ [false]).congr
    intro v
    have e : Direction.decode (w v.val) (y v.val) = none := by
      have z := v.property
      cases q : Direction.decode (w v.val) (y v.val) <;> simp [q] at z ⊢
    change _ = optionBits Graphs.triangles (extract B (k v.val) (d v.val) (y v.val))
    unfold extract
    rw [show Direction.decode (word B (k v.val) (d v.val)) (y v.val) = none from e]
    rfl

theorem programs (a : Fast Prod.fst (given Graphs.encode) (output B)) (b : Extraction B) :
    Programs B := by
  refine ⟨a,?_⟩
  have t := Fast.refl Prod.fst (given query)
  let g := fun z : Factor × Graphs.Data × Candidate => (z.1,z.2.1)
  exact checked (U := Factor × Graphs.Data × Candidate) (k := Prod.fst) (x := given query)
    (d := fun z => z.2.1) (y := fun z => z.2.2) b t.first t.second.first
    ((t.first.pair t.second.first).trans (a.pull g)) t.second.second

theorem of_checked (a : ∀ B, Fast Prod.fst (given Graphs.encode) (output B))
    (b : ∀ B, Extraction B) : APXHard :=
  Pins.of_graph_programs fun B => programs (a B) (b B)

end CubicHP.Machine.Stack.Coded
