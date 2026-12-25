module

public import CubicHP.StackProblem

/-! Single-tape algorithms on all encoded circuits for the constraint compiler and its assignment projection. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Layout

open NPComplete.CookLevin Amplify Clause Wires.Layout

abbrev Input := (n : ℕ) × Circuit n
def circuitBits (i : Input) := pairBits (unary i.1) (code (lower i.2))

theorem compile_machine :
    Poly circuitBits problemBits (fun i => i.2.compile.problem) := by
  apply Fast.poly ()
  have a := Fast.refl (fun _ => ()) circuitBits
  exact Emits.compiled (n := fun i : Input => i.1) (c := fun i => i.2) a.second a.first

abbrev Query := (i : Input) × i.2.compile.problem.State

def query (q : Query) := pairBits (circuitBits q.1) (binary (List.ofFn q.2))

def projection (q : Query) := List.ofFn (q.1.2.compile.values q.2)

theorem projected (q : Query) :
    (binary (List.ofFn q.2)).drop q.1.2.gates = binary (projection q) := by
  have v := q.1.2.counts.2
  have e (j : Fin q.1.1) : (q.1.2.compile.input j).val = q.1.2.gates + j.val := by
    rw [Wires.Layout.index (q.1.2.compile.input j),Wires.Layout.input,v]
    unfold Wires.Layout.slot
    omega
  unfold binary projection
  rw [← List.map_drop]
  apply congrArg (List.map finTwoEquiv)
  apply List.ext_getElem
  · simp only [List.length_drop,List.length_ofFn,v]
    omega
  · intro i h g
    rw [List.getElem_drop,List.getElem_ofFn,List.getElem_ofFn]
    apply congrArg q.2
    exact Fin.ext (e ⟨i,by simpa only [List.length_ofFn] using g⟩).symm

theorem projection_machine : Poly query binary projection := by
  apply Fast.poly ()
  have a := Fast.refl (fun _ => ()) query
  have b : Emits (fun _ => ()) query (fun q => lower q.1.2) := a.first.second
  apply (a.second.discard b.len).congr
  intro q
  rw [Wires.Layout.size,projected]

end CubicHP.Machine.Stack.Layout
