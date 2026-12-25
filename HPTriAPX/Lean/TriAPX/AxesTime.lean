module
public import TriAPX.CenterTime

/-! Read the directions by the precise quantization thresholds of
the chart. No assumption of a regular circuit is necessary. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Amplify Patch Finset Formula
variable {U V R : Type} {k : U → R} {x : U → Tape} {C : U → TriAPX.Circuit} {e r : U → ℤ} {a : U → Site}

theorem Check.choose {p : U → Prop} [DecidablePred p] {I : Type} {s t : U → I}
    (h : Check k x p) (u : Selects k x s) (v : Selects k x t) :
    Selects k x (fun y => if p y then s y else t y) := by
  intro g f
  apply (h.run.guard (u g f) (v g f)).congr
  intro y
  simp only [decide_eq_true_eq]
  split <;> rfl

theorem quantizeTime (d : Signed k x e) (h : Signed k x r) :
    Signed k x (fun u => quantize (e u) (r u)) :=
  ((((Signed.const _ _ 10).mul d).lt h).branch (.const _ _ 1)
    ((h.lt ((Signed.const _ _ (-10)).mul d)).branch (.const _ _ (-1)) (.const _ _ 0)))

theorem Location.step (d : Signed k x e) (h : Location k x a) :
    Location k x (fun u => readStep (e u) (a u)) :=
  ⟨quantizeTime d h.hor,quantizeTime d h.ver⟩

theorem Location.direction (h : Location k x a) :
    Selects k x (fun u => rayId (a u)) :=
  let t := fun i => h.eq (.const k x (vec i))
  (t 0).choose (.const _ _ 0) ((t 1).choose (.const _ _ 1)
    ((t 2).choose (.const _ _ 2) ((t 3).choose (.const _ _ 3)
      ((t 4).choose (.const _ _ 4) (.const _ _ 5)))))

theorem Location.dot (h : Location k x a) (b : Site) :
    Signed k x (fun u => proj b (a u)) :=
  ((Signed.const _ _ b.1).mul h.hor).add ((Signed.const _ _ b.2).mul h.ver)

theorem Location.axes (h : Location k x a) {b : U → Ray × Ray} (t : Selects k x b) :
    Location k x (fun u => axesMap (b u).1 (b u).2 (a u)) :=
  ⟨Signed.pick t (fun u j => -proj (Projection.sharedAxis j.2 j.1) (a u))
     (fun _ => (h.dot _).flip),
   Signed.pick t (fun u j => proj (Projection.axis (Projection.faceIndex j.1 j.2)) (a u))
     (fun _ => h.dot _)⟩

theorem RimTime.chart {q : U → ℕ} (h : RimTime k x C) (t : Count k x q)
    (d : Signed k x e) (s : Signed k x r) (v : Location k x a) :
    Location k x (fun u => (C u).roofMap (q u) (e u) (r u) (a u)) := by
  have m := s.half
  have l := m.add ((Signed.const _ _ 20).mul d)
  have z := Signed.nat t
  have p := h.sample (z.add m)
  have front := Location.step d ((h.sample (z.add l)).sub p)
  have back := Location.step d ((h.sample (z.sub l)).sub (h.sample (z.sub m)))
  have b := (front.add back).flip.direction.pair back.flip.direction
  exact ((v.sub p).axes b).add (b := fun u => (r u / 2,0)) ⟨m,.const _ _ 0⟩

end TriAPX.Program
