module

public import SquareHP.ReadSites

/-! Total time lookup on the precise square walk returned by the parser. -/
@[expose] public section
namespace SquareHP.Binary.IO
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.BinarySource
variable {U R : Type} {k : U → R} {x : U → Tape}

theorem Located.branch {p : U → Site} {b : U → Bool} (t : Fast k x (fun u => [b u]))
    (yes : Located (fun u : {v // b v = true} => k u.val) (fun u => x u.val) (fun u => p u.val))
    (no : Located (fun u : {v // b v = false} => k u.val) (fun u => x u.val) (fun u => p u.val)) :
    Located k x p :=
  ⟨⟨t.branch yes.left.pos no.left.pos,t.branch yes.left.neg no.left.neg⟩,
    ⟨t.branch yes.right.pos no.right.pos,t.branch yes.right.neg no.right.neg⟩⟩

theorem square_point {w : Word} {y : Candidate} {f : Fold w} (d : decode w y = some f)
    (i : Idx w) : project (Walks.point (liftWord w) y (ix w i)) = f.pos i := by
  obtain ⟨g,e,t,rfl⟩ := success d
  rw [← (Walks.accepted e).2]
  rfl

variable {w : U → Word} {y : U → Candidate} {f : ∀ u, Fold (w u)}

theorem indexed (a : Fast k x (fun u => binary (y u)))
    (d : ∀ u, decode (w u) (y u) = some (f u)) (i : ∀ u, Idx (w u))
    (b : Count k x (fun u => (i u).val)) : Located k x (fun u => (f u).pos (i u)) := by
  have e := Walks.point_at (w := fun u => liftWord (w u))
    (j := fun u => ix (w u) (i u)) a b
  apply Located.congr (p := fun u => project (Walks.point (liftWord (w u)) (y u)
    (ix (w u) (i u)))) ⟨e.first,e.second⟩
  exact fun u => square_point (d u) _

theorem timed (a : Fast k x (fun u => binary (y u)))
    (d : ∀ u, decode (w u) (y u) = some (f u)) (l : Count k x (fun u => (w u).length))
    {i : U → ℕ} (b : Count k x i) : Located k x (fun u => (f u).atTime (i u)) := by
  apply Located.branch (lessN b l)
  · let V := {u // decide (i u < (w u).length) = true}
    let j (v : V) : Idx (w v.val) := ⟨i v.val, of_decide_eq_true v.property⟩
    apply (indexed (y := fun v : V => y v.val) (a.pull Subtype.val)
      (fun v => d v.val) j (b.pull Subtype.val)).congr
    exact fun v => ((f v.val).at_index (j v)).symm
  apply (Located.const _ _ 0).congr
  intro v
  rw [Fold.atTime,dite_eq_right (of_decide_eq_false v.property)]

end SquareHP.Binary.IO
