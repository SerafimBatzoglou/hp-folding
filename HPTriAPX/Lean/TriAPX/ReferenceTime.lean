module
public import TriAPX.GateQuery

/-! Only the last frame and the patch link affect the output. Read
its time and chart, then map the local disk center. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Amplify Patch Finset Formula

structure Reference {U R : Type} (k : U → R) (x : U → Tape)
    {w : U → Word} (P : ∀ u, Plan (w u)) : Prop where
  guards : Count k x (fun u => (P u).k)
  error : Signed k x (fun u => (P u).E)
  radius : Signed k x (fun u => (P u).R)
  disk : Signed k x (fun u => (P u).M)
  a : BoundaryQuery k x (fun u => ((P u).U.unit 2).A)
  b : BoundaryQuery k x (fun u => ((P u).U.unit 2).B)
  patch : BoundaryQuery k x (fun u => (P u).U.patch)

def datum {w : Word} (P : Plan w) (f : Fold w) (sm : 22 * deficit f < P.k) : RoofData f :=
  ⟨fun i => (P.U.unit i).pick P.cap P.odd P.tail sm,P.U.patch.pick P.cap P.odd P.tail sm⟩

namespace Reference
variable {U V R : Type} {k : U → R} {x : U → Tape} {w : U → Word} {f : ∀ u, Fold (w u)} {P : ∀ u, Plan (w u)} {d : ∀ u, LocalUnit (w u)}
  {s : U → ℤ} (h : Reference k x P)
include h

theorem pull {g : V → U} {z : V → Tape}
    (src : Fast (fun v => k (g v)) z (fun v => x (g v))) :
    Reference (fun v => k (g v)) z (fun v => P (g v)) :=
  ⟨Pins.count_from h.guards src,h.error.pull src,h.radius.pull src,h.disk.pull src,
    h.a.pull src,h.b.pull src,h.patch.pull src⟩

theorem spine (p : Observation k x f) (sm : ∀ u, 22 * deficit (f u) < (P u).k) :
    Spliced k x (fun u => (datum (P u) (f u) (sm u)).pair) :=
  let cap := fun u => (P u).cap
  let odd := fun u => (P u).odd
  let tail := fun u => (P u).tail
  ⟨h.a.picked p cap odd tail sm,h.b.picked p cap odd tail sm⟩

theorem clock (p : Observation k x f) (sm : ∀ u, 22 * deficit (f u) < (P u).k) :
    Count k x (fun u => (datum (P u) (f u) (sm u)).time) :=
  let b := h.spine p sm
  let t := h.patch.picked p (fun u => (P u).cap) (fun u => (P u).odd) (fun u => (P u).tail) sm
  b.first.succ.add (b.b.right.sub t.right)

theorem read (p : Observation k x f) (sm : ∀ u, 22 * deficit (f u) < (P u).k)
    (q : GateQuery k x d) (ok : ∀ u, (d u).good (f u)) :
    Location k x (fun u => (datum (P u) (f u) (sm u)).read (P u).E (P u).R
      ((d u).unit (P u).cap (f u) (ok u)) (P u).M) := by
  have b := (h.spine p sm).rim p.walk
  have t := (q.splice p (fun u => (P u).cap) ok).rim p.walk
  exact b.chart (h.clock p sm) h.error h.radius (t.center h.disk)

end Reference
end TriAPX.Program
