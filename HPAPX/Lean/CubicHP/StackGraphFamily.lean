module

public import CubicHP.StackGraphQuery

/-! Generate the actual graph family in threshold order on the original APX inputs. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Pins

open Amplify Normalize Ratios
variable {T : Task} (A : T.Approximation) (H : Hardware T)

def graphAt (z : Input A) := Patches.build (amplified A H amplifier z)

theorem graph_at : Graphs.Emits Input.ratio (payload A) (graphAt A H) :=
  Graphs.emit (d := fun z => Triples.build (amplified A H amplifier z))
    (fun z => Patches.cover (amplified A H amplifier z)) (matched_at A H)

def graphs (r : Factor) (i : T.Input) :=
  List.ofFn (fun j => Patches.build (encodedAt amplifier (H.family A r i) j).out)

def graphBits (d : List Graphs.Data) := tableBits (d.map Graphs.encode)

theorem graphs_fast : Fast Prod.fst (given T.enc)
    (fun z => graphBits (graphs A H z.1 z.2)) := by
  simp only [graphBits,graphs,List.map_ofFn,Function.comp_def]
  have a := Fast.refl Prod.fst (given T.enc)
  refine Table.ofFn (levels_call A.B a.first) ?_
  intro V f y j src i
  let z := fun v => (⟨(f v).1,(f v).2,j v⟩ : Input A)
  exact (src.first.pair (src.second.pair i)).trans (Fast.pull (graph_at A H) z)

theorem graphs_uniform : Computes (given T.enc) graphBits (fun z => graphs A H z.1 z.2) :=
  Fast.computes (graphs_fast A H)

theorem graphs_poly (r : Factor) : Poly T.enc graphBits (graphs A H r) :=
  fix (f := graphs A H) (graphs_fast A H) r

theorem built (p : Problem) :
    (Patches.build p).edges = Patch.graph (Clause.covered (Clause.cycle (Forms.reduced p))) := rfl

theorem parts_eq {J n R C : ℕ} (D : Amplifier R C)
    (c : Fin J → Circuit (BinarySource.bits n)) (j : Fin J) :
    (Patches.build (encodedAt D c j).out).edges = parts D c j :=
  built (encodedAt D c j).out

end CubicHP.Machine.Stack.Pins
