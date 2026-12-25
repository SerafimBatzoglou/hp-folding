module

public import HP3D.Assembly

/-! One polynomial-time transducer for the complete algorithm, with all
three constant budgets hardwired. -/
@[expose] public section
namespace HP3D.Cost
open FccHP CubicHP.Machine.Stack

variable {U : Type} {x : U → Bits} {s : U → Word} {n : U → ℕ}

theorem Input.slice (a : Input x s) (i : Num x n) (m : ℕ) :
    Input x (fun u => Search.slice (s u) (n u) m) :=
  (a.drop (a.cut i)).take ((a.cut (i.add (Num.lit _ m))).sub (a.cut i))

theorem Num.join (h : Num x n) {f : U → ℕ → Path}
    (compute : ∀ {V : Type} (g : V → U) {w : V → Bits} {j : V → ℕ},
      Writes w (fun v => x (g v)) → Num w j → Motion w (fun v => f (g v) (j v))) :
    Motion x (fun u => (List.range (n u)).flatMap (f u)) := by
  intro code
  apply (h.collect (f := fun u i => (f u i).flatMap code)
    (fun {_} g {_ _} src j => compute g src j code)).congr
  intro u
  exact List.flatMap_assoc.symm

theorem Input.assemble (a : Input x s) (k m : ℕ) :
    Motion x (fun u => Search.assemble k m (s u)) := by
  have n : Num x (fun u => Search.blocks (s u) m) := a.hydro.div (Num.lit _ m)
  have left := (a.cut (Num.lit x 0)).run up
  have right := Num.run (a.len.sub (a.cut (n.mul (Num.lit x m)))) up
  have mid := n.join (f := fun u j => Search.choose true ((k+1)*m)
    (Search.slice (s u) (j*m) m))
    (fun {_} g {_ _} src j =>
      ((a.via g src).slice (j.mul (Num.lit _ m)) m).choose true _)
  exact left.append (mid.append right)

theorem Input.large (a : Input x s) (k m : ℕ) :
    Motion x (fun u => paddedWord m (Search.best k m) (s u)) := by
  simpa only [Search.assembled] using a.assemble k m

theorem Input.machine (a : Input x s) (k m b : ℕ) :
    Writes x (fun u => (combined m (Search.best k m)
      (Search.choose false b) (s u)).tail.flatMap encode) := by
  have test := (Num.lit _ (threshold m)).cmp a.hydro
  apply (test.branch (a.large k m).bits (a.choose false b).bits).congr
  intro u
  simp only [combined]
  split <;> rfl

end HP3D.Cost

namespace HP3D
open CubicHP.Machine.Stack FccHP

theorem search_time : SearchTime := by
  intro k m b _ hb
  refine ⟨Search.best k m,Search.choose false b,Search.selects k m,Search.maximizes hb,?_⟩
  have w : Cost.Input letters id := Cost.Writes.input letters
  exact Fast.poly () (b := id) (f := fun s => (combined m (Search.best k m)
    (Search.choose false b) s).tail.flatMap encode) (w.machine k m b)

/-- No outstanding complexity assumptions. -/
theorem geometric_reduction (upper : Halo) (localBound : Homogeneous)
    (small : BoundedTurns) : ThreeQuarters := reduction upper localBound small search_time

end HP3D
