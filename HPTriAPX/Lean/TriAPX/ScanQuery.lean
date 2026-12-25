module
public import TriAPX.ContactTime

/-! Test scan membership by exhaustive competition at both endpoints.
Restrict the scan to an interval pair or to two specified markers. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Amplify Patch Finset Formula

structure Limits {U R : Type} (k : U → R) (x : U → Tape) (s : U → Segment) : Prop where
  lo : Count k x (fun u => (s u).lo)
  hi : Count k x (fun u => (s u).hi)

namespace Observation
variable {U V R : Type} {k : U → R} {x : U → Tape} {w : U → Word} {f : ∀ u, Fold (w u)}
  (h : Observation k x f)
include h

theorem scan : Pool k x (fun u => (f u).scan) := by
  intro W g z j src idx
  have b := h.text.pull src
  have c := h.candidates.pull src
  have r := idx.rank b.length
  have m := allEdges b.length (fun y a => a ∈ (f (g y)).candidates →
    ¬ Disjoint (roots (j y)) (roots a) → rankEdge (j y) ≤ rankEdge a) (by
    intro L l d a t q
    have v := b.pull t
    exact ((c.pull t).mem q).imp ((v.shared (idx.pull t) q).imp
      (Check.le (Pins.count_from r t) (q.rank v.length))))
  exact ((c.mem idx).and m).iff fun _ => by simp only [Fold.scan,mem_filter]

theorem guardPool {m : U → ℕ} (b : ∀ u, GuardPair (w u) (m u))
    (a : Limits k x (fun u => (b u).front)) (c : Limits k x (fun u => (b u).rear)) :
    Pool k x (fun u => (b u).pool (f u)) := by
  intro W g z j src idx
  have p := Check.le (Pins.count_from a.lo src) idx.left
  have q := Check.le idx.left (Pins.count_from a.hi src)
  have r := Check.le (Pins.count_from c.lo src) idx.right
  have s := Check.le idx.right (Pins.count_from c.hi src)
  exact ((h.scan W g z j src idx).and (p.and (q.and (r.and s)))).iff
    fun _ => by simp only [GuardPair.pool,mem_filter]

theorem localPool (b : ∀ u, LocalPair (w u))
    (a : Count k x (fun u => (b u).u.val)) (c : Count k x (fun u => (b u).v.val)) :
    Pool k x (fun u => (b u).pool (f u)) := by
  intro W g z j src idx
  have t := h.text.pull src
  have p := indexEq (t.rootTime idx.left) (Pins.count_from a src)
  have q := indexEq (t.rootTime idx.right) (Pins.count_from c src)
  exact ((h.scan W g z j src idx).and (p.and q)).iff
    fun _ => by simp only [LocalPair.pool,mem_filter]

end Observation
end TriAPX.Program
