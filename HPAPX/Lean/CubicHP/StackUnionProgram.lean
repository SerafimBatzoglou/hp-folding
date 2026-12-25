module

public import CubicHP.StackUnionCollect

/-! Generate the single weighted graph of the actual reduction for any approximation witness. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Pins

open NPComplete.CookLevin Amplify Normalize Ratios Threshold BinarySource
variable {T : Task} (A : T.Approximation) (H : Hardware T)

def radius (r : Factor) := parameter (Q threshold) 36 (Machine.levels A r)

def sizes (z : Factor × T.Input) := TransferSize.partSize amplifier (H.family A z.1 z.2)

def components (z : Factor × T.Input) : ∀ i, Graph (sizes A H z i) :=
  parts amplifier (H.family A z.1 z.2)

def retrieveAt (z : Factor × T.Input) : ∀ i, Finset (EdgeTriple (sizes A H z i)) → Candidate :=
  retrieve amplifier (H.family A z.1 z.2)

def combined (r : Factor) (x : T.Input) :=
  Unions.graph (radius A r) (components A H (r,x))

theorem graphs_table {J n R C : ℕ} (D : Amplifier R C)
    (c : Fin J → Circuit (BinarySource.bits n)) :
    graphBits (List.ofFn fun j => Patches.build (encodedAt D c j).out) =
      tableBits (List.ofFn fun j =>
        Graphs.encode ⟨TransferSize.partSize D c j,parts D c j⟩) := by
  simp only [graphBits,List.map_ofFn,Function.comp_def]
  rfl

theorem family : Unions.Family Prod.fst (given T.enc) (Machine.levels A) (radius A)
    (s := sizes A H) (components A H) := by
  have q := Fast.refl Prod.fst (given T.enc)
  refine Unions.family (J := Machine.levels A) (r := radius A) (s := sizes A H)
    (G := components A H) (parameter_call (Q threshold) 36 A.B q.first)
    (fun _ => Nat.pow_pos (by decide : 0 < 2))
    (fun z => TransferSize.positive amplifier (H.family A z.1 z.2)) ?_
  exact (graphs_fast A H).congr fun z => graphs_table amplifier (H.family A z.1 z.2)

theorem combined_fast :
    Graphs.Emits Prod.fst (given T.enc) (fun z => combined A H z.1 z.2) :=
  (family A H).emit

theorem combined_uniform :
    Computes (given T.enc) Graphs.encode (fun z => combined A H z.1 z.2) :=
  Fast.computes (combined_fast A H)

theorem combined_poly (r : Factor) : Poly T.enc Graphs.encode (combined A H r) :=
  fix (f := combined A H) (combined_fast A H) r

theorem component_decoder :
    Unions.Decoder Prod.fst (given T.enc) (s := sizes A H) (retrieveAt A H) := by
  intro W f z j q src idx b
  let g := fun w => (⟨⟨(f w).1,(f w).2,j w⟩,q w⟩ : PackingInput A H)
  have t := ((src.first.pair (src.second.pair idx)).pair b).trans
    (Fast.pull (fromGraph_fast A H) g)
  exact t.congr fun w => congrArg binary
    (retrieve_eq amplifier (H.family A (f w).1 (f w).2) (j w) (q w))

end CubicHP.Machine.Stack.Pins
