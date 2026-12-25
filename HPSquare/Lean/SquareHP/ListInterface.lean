module

public import SquareHP.TriangleMask
public import SquareHP.SquareVerifier

/-! Reduce the two graph programs to input-indexed computation for
    the square generator and its selected matching rows. -/
@[expose] public section
namespace SquareHP.Binary.IO
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.BinarySource
variable {U R : Type} {k : U → R} {x : U → Tape}
  {g : U → Graphs.Data} {y : U → Candidate}

/-- For every tape with access to the size and three columns of
    the matching list, write the literal word. For a decoded walk
    return the yes/no predicate for the actual chosen indices. -/
structure ListPrograms : Prop where
  write : ∀ {U R : Type} {k : U → R} {x : U → Tape} {A : U → Rails.Instance},
    Described k x A → Fast k x (fun u => binary (bits (A u).word))
  select : ∀ {U R : Type} {k : U → R} {x : U → Tape} {A : U → Rails.Instance}
    {y : U → Candidate} {f : ∀ u, Fold (A u).word},
    Described k x A → Fast k x (fun u => binary (y u)) →
    (∀ u, decode (A u).word (y u) = some (f u)) →
    TestsSet k x (fun u => (A u).decode (f u))

theorem emit_fast (h : ListPrograms) (t : Graphs.Emits k x g) :
    Fast k x (fun u => binary (bits (graphWord (g u)))) := by
  apply t.len.pos.branch
  · let V := {u // decide (0 < (g u).n) = true}
    have a : Graphs.Emits _ _ (fun u : V => g u.val) := Fast.pull t Subtype.val
    apply (h.write (from_graph a
      (fun u => of_decide_eq_true u.property))).congr
    intro u
    rw [graphWord,dite_eq_left (of_decide_eq_true u.property)]
    rfl
  apply (Fast.const _ _ []).congr
  intro u
  rw [graphWord,dite_eq_right (of_decide_eq_false u.property)]
  rfl

theorem known_height {A : U → Rails.Instance}
    (h : Fast k x (fun u => binary (bits (A u).word))) :
    Count k x (fun u => (liftWord (A u).word).length) := by
  apply (Count.len h).congr
  intro u
  simp [bits]

theorem read_positive (h : ListPrograms) (t : Graphs.Emits k x g)
    (p : ∀ u, 0 < (g u).n) (a : Fast k x (fun u => binary (y u))) :
    Fast k x (fun u => optionBits Graphs.triangles (graphRead (g u) (y u))) := by
  let A := fun u => Bridge.matching (g u).edges (p u)
  have d : Described k x A := from_graph t p
  have b := Machines.validate (w := fun u => (A u).word) (y := y) a
    (known_height (A := A) (h.write d))
  apply b.branch
  · let V := {u // (decode (A u).word (y u)).isSome = true}
    have ok (v : V) := Option.isSome_iff_exists.mp v.property
    choose f e using ok
    let q := fun v : V => v.val
    have z : Graphs.Emits _ _ (fun v => g (q v)) := Fast.pull t q
    have s := h.select (A := A ∘ q) (y := y ∘ q) (f := f)
      (from_graph z (fun v => p (q v))) (a.pull q) e
    have m := tabulate z (fun v => p (q v)) s
    apply ((Fast.const _ _ [true]).append m).congr
    intro v
    rw [graphRead,dite_eq_left (p v.val)]
    have eq : decode (Bridge.target (g v.val).edges (p v.val)) (y v.val) = some (f v) := e v
    rw [eq]
    rfl
  apply (Fast.const _ _ [false]).congr
  intro v
  rw [graphRead,dite_eq_left (p v.val)]
  have eq : decode (Bridge.target (g v.val).edges (p v.val)) (y v.val) = none :=
    Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp v.property)
  rw [eq]
  rfl

end SquareHP.Binary.IO

namespace SquareHP.Binary.IO
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.BinarySource

theorem read_fast (h : ListPrograms) {U R : Type} {k : U → R} {x : U → Tape}
    {g : U → Graphs.Data} {y : U → Candidate}
    (t : Graphs.Emits k x g) (a : Fast k x (fun u => binary (y u))) :
    Fast k x (fun u => optionBits Graphs.triangles (graphRead (g u) (y u))) := by
  apply t.len.pos.branch
  · let V := {u // decide (0 < (g u).n) = true}
    have d : Graphs.Emits _ _ (fun u : V => g u.val) := Fast.pull t Subtype.val
    exact read_positive (y := fun u : V => y u.val) h d
      (fun u => of_decide_eq_true u.property) (a.pull Subtype.val)
  apply (Fast.const _ _ [false]).congr
  intro u
  rw [graphRead,dite_eq_right (of_decide_eq_false u.property)]
  rfl

theorem graph_programs (h : ListPrograms) : Programs := by
  constructor
  · have a := Fast.refl Prod.fst (given Graphs.encode)
    exact emit_fast (g := Prod.snd) h a.second
  have a := Fast.refl Prod.fst (given Coded.query)
  exact read_fast (U := CubicHP.Ratios.Factor × Graphs.Data × Candidate) (g := fun z => z.2.1) (y := fun z => z.2.2) h a.second.first a.second.second

theorem list_sufficient (h : ListPrograms) : Binary.APXHard := sufficient (graph_programs h)

end SquareHP.Binary.IO
