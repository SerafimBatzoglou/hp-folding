module

public import CubicHP.StackCertifiedAmplifier

/-! All amplified source systems and arbitrary-assignment candidates, with no extra program assumptions. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Pins

open Amplify Normalize Ratios
variable {T : Task} (A : T.Approximation) (H : Hardware T)

def systems (r : Factor) (i : T.Input) :=
  List.ofFn (fun j => (encodedAt amplifier (H.family A r i) j).out)

theorem systems_fast : Fast Prod.fst (given T.enc)
    (fun z => familyBits (systems A H z.1 z.2)) := by
  simp only [familyBits,systems,List.map_ofFn,Function.comp_def]
  exact amplified_table A H Rounds.step

theorem systems_uniform : Computes (given T.enc) familyBits
    (fun z => systems A H z.1 z.2) := Fast.computes (systems_fast A H)

theorem systems_poly (r : Factor) : Poly T.enc familyBits (systems A H r) :=
  fix (f := systems A H) (systems_fast A H) r

def decoded (u : After A H amplifier) :=
  candidate amplifier (H.family A u.1.ratio u.1.src) u.1.test u.2

theorem decoded_fast : Fast (fun u => u.1.ratio) (afterBits A H amplifier)
    (fun u => binary (decoded A H u)) :=
  amplified_candidate A H Rounds.step

theorem decoded_uniform : Computes (afterBits A H amplifier) binary (decoded A H) :=
  Fast.computes (decoded_fast A H)

include A in
theorem source_machines :
    ∃ D : Hardware T,
      Computes (given T.enc) familyBits (fun z => systems A D z.1 z.2) ∧
      (∀ r, Poly T.enc familyBits (systems A D r)) ∧
      Fast (fun u => u.1.ratio) (afterBits A D amplifier) (fun u => binary (decoded A D u)) := by
  obtain ⟨D⟩ := hardware A
  exact ⟨D,systems_uniform A D,systems_poly A D,decoded_fast A D⟩

end CubicHP.Machine.Stack.Pins
