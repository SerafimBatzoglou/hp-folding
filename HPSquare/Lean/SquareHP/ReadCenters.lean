module

public import SquareHP.ReadMarkers

/-! Compute the two arrays used in the actual recovery proof. -/
@[expose] public section
namespace SquareHP.Binary.IO
open CubicHP.Machine CubicHP.Machine.Stack Rails CubicHP.BinarySource
variable {U R : Type} {k : U → R} {x : U → Tape}

variable {A : U → Instance} {y : U → Candidate} {f : ∀ u, Fold (A u).word}

structure Reading (k : U → R) (x : U → Tape) (A : U → Instance)
    (y : U → Candidate) (f : ∀ u, Fold (A u).word) : Prop where
  data : Described k x A
  bits : Fast k x (fun u => binary (y u))
  accepted : ∀ u, decode (A u).word (y u) = some (f u)

namespace Reading
variable {i j l : U → ℕ} (d : Reading k x A y f)
include d

theorem take {V : Type} (g : V → U) {z : V → Tape}
    (src : Fast (fun v => k (g v)) z (fun v => x (g v))) :
    Reading (fun v => k (g v)) z (fun v => A (g v)) (fun v => y (g v)) (fun v => f (g v)) :=
  ⟨d.data.take g src,src.trans (d.bits.pull g),fun v => d.accepted (g v)⟩

theorem origin (a : Count k x l) (b : Count k x j) :
    Located k x (fun u => (A u).plan.origin (f u) (l u) (j u)) :=
  timed d.bits d.accepted d.data.length (d.data.originTime a b)

theorem chart : Charted k x (fun u => (A u).plan.reader (f u)) :=
  let c := Count.const k x
  Charted.read (d.origin (c 4) (c 1)) (d.origin (c 4) (c 2)) (d.origin (c 16) (c 1))

theorem point (b : Count k x j) : Located k x (fun u => (A u).plan.center (f u) (j u)) :=
  d.chart.locate (d.origin (Count.const k x 10) b) (Signed.ofN d.data.Z)

theorem vector (b : Count k x j) : Located k x (fun u => (A u).plan.vector (f u) (j u)) :=
  let c := Count.const k x 10
  d.chart.direction ((d.origin c b).axis (d.origin c b.succ))

theorem axes (a : Count k x i) : Located k x (fun u => (A u).axes (f u) (i u)) :=
  d.vector (d.data.start a)

theorem centers (a : Count k x i) (b : Count k x j) :
    Located k x (fun u => (A u).centers (f u) (i u) (j u)) :=
  let t := d.data.start a
  (d.point t).translate (d.vector t) (d.data.nominal t (t.add b))

end Reading
end SquareHP.Binary.IO
