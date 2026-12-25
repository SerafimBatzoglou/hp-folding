module

public import CubicHP.StackGameBits

/-! Return all vertex labels in the supplied numbering from any ternary assignment. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Games

open NPComplete.CookLevin Amplify LongCode
variable {U B : Type} {V I : U → Type} (v : ∀ u, Numbering (V u))
  (i : ∀ u, Numbering (I u)) (b : Numbering B) (G : ∀ u, Game (V u) (I u) B)
  [∀ u, Nonempty (I u)]

abbrev Query := (u : U) × ((G u).compile (v u) (i u) b).State
def query (q : Query v i b G) := pairBits (encoded v i b G q.1) (binary (List.ofFn q.2))

variable [Fintype B] [DecidableEq B] [Inhabited B]

def recovered (q : Query v i b G) :=
  List.ofFn fun j =>
    (G q.1).back (v q.1) (i q.1) b q.2 ((v q.1).idx.symm j)

def labels (t : List B) := tableBits (t.map fun a => unary (b.idx a).val)

theorem decode_machine : Poly (query v i b G) (labels b) (recovered v i b G) := by
  let key := fun _ : Query v i b G => ()
  have input := Fast.refl key (query v i b G)
  let w := fun q : Query v i b G => v q.1
  let e := fun q : Query v i b G => i q.1
  let g := fun q : Query v i b G => G q.1
  have a := read w e b g input.first
  apply Fast.poly ()
  simp only [labels,recovered,List.map_ofFn,Function.comp_def]
  apply Table.ofFn a.vertices
  intro W f z j src idx
  have n := Pins.count_from a.vertices src
  have m := Pins.count_from a.edges src
  have y := src.trans (input.second.pull f)
  let vertex := fun u => (w (f u)).idx.symm (j u)
  have t : Count (fun u => key (f u)) z (atIndex (fun u => w (f u)) vertex) := by
    apply idx.congr
    intro u
    simp only [atIndex,vertex,Equiv.apply_symm_apply]
  have d := back (v := fun u => w (f u)) (i := fun u => e (f u)) (G := fun u => g (f u))
    b n m (fun u => (f u).2) y t
  exact d.value fun a => (b.idx a).val

end CubicHP.Machine.Stack.Games
