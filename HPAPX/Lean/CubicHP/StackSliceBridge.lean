module

public import CubicHP.StackSliceRecovery

/-! Reduce both graph programs to generating the actual word, endpoint names and packet addresses. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Coded

open Ratios Amplify BinarySource NPComplete.CookLevin

def fromCodes {r : ℕ} (g : Graphs.Data) (γ : CubicHP.Code.Family r)
    (big : 4096 ≤ r) : Slices.Plan where
  graph := g
  M := CubicHP.Code.packets r g.n
  w := r^4
  pos := Nat.pow_pos (by omega)
  name := g.edges.names γ

theorem decode_eq {r : ℕ} (g : Graphs.Data) (γ : CubicHP.Code.Family r) (big : 4096 ≤ r)
    (f : Fold (g.edges.codedWord γ)) :
    let p := fromCodes g γ big
    p.graph.edges.recover p.name p.pos f = g.edges.decodeWord γ big f := rfl

theorem decode_codes {U R : Type} {k : U → R} {x : U → Tape} {r : U → ℕ}
    (g : U → Graphs.Data) (γ : ∀ u, CubicHP.Code.Family (r u)) (big : ∀ u, 4096 ≤ r u)
    (t : Slices.Layout k x (fun u => fromCodes (g u) (γ u) (big u)))
    (f : ∀ u, Fold ((g u).edges.codedWord (γ u))) (h : Walks.Access k x f) :
    Fast k x (fun u => Graphs.triangles ((g u).edges.decodeWord (γ u) (big u) (f u))) :=
  by
    have z := Slices.recovery t (f := f) h
    exact z.congr fun u => congrArg Graphs.triangles (decode_eq (g u) (γ u) (big u) (f u))

def plan (B : ℕ) (z : Factor × Graphs.Data) :=
  fromCodes z.2 (labels B z.1) (Threshold.ready (Q threshold) 36 (steps B z.1)).big

structure LayoutProgram (B : ℕ) : Prop where
  emit : Fast Prod.fst (given Graphs.encode) (output B)
  layout : Slices.Layout Prod.fst (given Graphs.encode) (plan B)

theorem decode_layout {B : ℕ} (a : Slices.Layout Prod.fst (given Graphs.encode) (plan B)) :
    Extraction B := by
  intro U k x d f r g _ h
  let q := fun u => (k u,d u)
  have v : Fast k x (fun u => given Graphs.encode (q u)) := r.pair g
  exact decode_codes d (fun u => labels B (k u))
    (fun u => (Threshold.ready (Q threshold) 36 (steps B (k u))).big) (a.take q v) f h

theorem of_layout (h : ∀ B, LayoutProgram B) : APXHard :=
  of_checked (fun B => (h B).emit) (fun B => decode_layout (h B).layout)

end CubicHP.Machine.Stack.Coded
