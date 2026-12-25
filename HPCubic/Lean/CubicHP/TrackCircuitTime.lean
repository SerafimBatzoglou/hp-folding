module

public import CubicHP.TrackClockTime

/-! Compute each position of the assembled circuit using a constant
number of track queries and the selected schedule. -/
@[expose] public section
namespace CubicHP.Ratio.Cost
open Slide CubicHP.Machine.Stack
noncomputable section

variable {U : Type} {x : U → Bits} {w : U → Word} {i d : U → ℕ} {p : U → Site}
    {c : U → Scene} {T : U → Tracks}

def TrackTime (x : U → Bits) (T : U → Tracks) :=
  ∀ o b, ∀ {j : U → ℕ}, Num x j → Location x (fun u => T u o b (j u))

theorem Location.trackMirror (m : Num x d) (v : Location x p) :
    Location x (fun u => Slide.mirror (d u) (p u)) := by
  have r := Num.signed (m.sub (Num.lit _ 1))
  exact .xyz (r.sub v.second) (r.sub v.first) v.third

theorem Num.connector (o : Bool) (m : Num x d) (j : Num x i) :
    Location x (fun u => Slide.connector o (d u) (i u)) := by
  have v := m.link 0 j
  cases o
  · exact .xyz (v.third.add (.const _ 1)) v.second v.first
  exact .xyz v.second v.third v.first

namespace SceneTime

variable (h : SceneTime x c w)
include h

theorem install (v : TrackTime x T) :
    TrackTime x (fun u => (c u).install (w u) (T u)) := by
  intro o b j m
  have z := v o b ((h.duration o b).sub m)
  have a := (h.rev o).loc (Location.trackMirror h.n z) (v o b m)
  apply (Location.place ((Num.lit _ 2).mul h.n) o (h.base b) a).congr
  intro u
  simp only [Scene.install,Scene.chronological,ite_apply,reflected]

theorem rowPath (v : TrackTime x T) (o : Bool) (j : Num x i) :
    Location x (fun u => (c u).rowPath (w u) (T u) o (i u)) := by
  have l := h.endAt o false
  have r := h.startAt o true
  have turn := Num.turn ((Num.lit _ 2).mul h.n) o (r.sub l) (j.sub l)
  exact (j.cmp l).loc (v o false (j.sub (h.startAt o false)))
    ((j.lt r).loc turn (v o true (j.sub r)))

theorem joined (v : TrackTime x T) (j : Num x i) :
    Location x (fun u => (c u).joined (w u) (T u) (i u)) := by
  have l := h.finish false
  have r := h.stamp true (Num.lit _ 0)
  exact (j.cmp l).loc (h.rowPath v false j)
    ((j.lt r).loc (Num.connector false (r.sub l) (j.sub l)) (h.rowPath v true j))

theorem path (a : Input x w) (v : TrackTime x T) (j : Num x i) :
    Location x (fun u => (c u).path (w u) (T u) (i u)) := by
  have l := h.finish true
  exact (j.cmp l).loc (h.joined v j) (Num.connector true (a.period.sub l) (j.sub l))

theorem tick (a : Input x w) (j : Num x i) :
    Num x (fun u => Weave.tick (w u) ((c u).zero (w u)) (i u)) :=
  Num.mod ((((Num.lit _ 2).mul a.period).sub h.zero).add j) a.period

end SceneTime
end
end CubicHP.Ratio.Cost
