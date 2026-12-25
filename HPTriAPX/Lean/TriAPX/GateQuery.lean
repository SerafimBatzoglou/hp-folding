module
public import TriAPX.AxesTime

/-! Query all four prescribed marker pairs and use the same two
selected contacts as the mathematical decoder. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Amplify Patch Finset Formula

structure GateQuery {U R : Type} (k : U → R) (x : U → Tape)
    {w : U → Word} (d : ∀ u, LocalUnit (w u)) : Prop where
  left : ∀ j, Count k x (fun u => ((d u).pair j).u.val)
  right : ∀ j, Count k x (fun u => ((d u).pair j).v.val)

namespace GateQuery
variable {U V R : Type} {k : U → R} {x : U → Tape} {w : U → Word} {f : ∀ u, Fold (w u)} {d : ∀ u, LocalUnit (w u)}
    (h : GateQuery k x d)
include h

theorem pull {g : V → U} {z : V → Tape}
    (src : Fast (fun v => k (g v)) z (fun v => x (g v))) :
    GateQuery (fun v => k (g v)) z (fun v => d (g v)) :=
  ⟨fun j => Pins.count_from (h.left j) src,fun j => Pins.count_from (h.right j) src⟩

theorem good (p : Observation k x f) :
    Check k x (fun u => (d u).good (f u)) := by
  have t := Check.fixed (fun u j => ¬ (((d u).pair j).pool (f u)).Nonempty)
    (fun j => ((p.localPool (fun u => (d u).pair j) (h.left j) (h.right j)).nonempty
      p.text.length).opposite)
  exact t.opposite.iff fun _ => by simp only [LocalUnit.good,not_exists,not_not]

theorem splice (p : Observation k x f) (cap : ∀ u, Isolated (w u))
    (ok : ∀ u, (d u).good (f u)) :
    Spliced k x (fun u => (d u).unit (cap u) (f u) (ok u)) :=
  let a := fun j => (p.localPool (fun u => (d u).pair j) (h.left j) (h.right j)).pick
    p.text.length (fun u => ok u j)
  ⟨a 0,a 1⟩

end GateQuery

structure BoundaryQuery {U R : Type} (k : U → R) (x : U → Tape)
    {w : U → Word} {m : U → ℕ} (a : ∀ u, GuardPair (w u) (m u)) : Prop where
  front : Limits k x (fun u => (a u).front)
  rear : Limits k x (fun u => (a u).rear)

namespace BoundaryQuery
variable {U V R : Type} {k : U → R} {x : U → Tape} {w : U → Word} {f : ∀ u, Fold (w u)} {m s : U → ℕ} {a : ∀ u, GuardPair (w u) (m u)}
    (h : BoundaryQuery k x a)
include h

theorem pull {g : V → U} {z : V → Tape}
    (src : Fast (fun v => k (g v)) z (fun v => x (g v))) :
    BoundaryQuery (fun v => k (g v)) z (fun v => a (g v)) :=
  let b := fun {q : U → Segment} (t : Limits k x q) =>
    (⟨Pins.count_from t.lo src,Pins.count_from t.hi src⟩ :
      Limits (fun v => k (g v)) z (fun v => q (g v)))
  ⟨b h.front,b h.rear⟩

theorem picked (p : Observation k x f) (cap : ∀ u, Isolated (w u)) (odd : ∀ u, OddBlocks (w u))
    (tail : ∀ u, Tailed (w u) (s u)) (small : ∀ u, 22 * deficit (f u) < m u) :
    Ends k x (fun u => (a u).pick (cap u) (odd u) (tail u) (small u)) :=
  (p.guardPool a h.front h.rear).pick p.text.length
    (fun u => (a u).pool_ne (cap u) (odd u) (tail u) (small u))

end BoundaryQuery
end TriAPX.Program
