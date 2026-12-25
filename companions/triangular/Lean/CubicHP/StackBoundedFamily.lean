module

public import CubicHP.StackStateInput

/-! Compute the signed formulas used by the matching construction and recover candidates from all assignments. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Pins

open Amplify Normalize Ratios Clause Constraint
variable {T : Task} (A : T.Approximation) (H : Hardware T)

def splitAt (z : Input A) :=
  let c := H.family A z.ratio z.src
  splitFamily (formulas (rows amplifier c)) (edges amplifier c) z.test

theorem signed : Forms.Ready Input.ratio (payload A) (splitAt A H) :=
  (Forms.clauses (amplified_fast A H Rounds.step)).split

def limited (r : Factor) (i : T.Input) :=
  List.ofFn (fun j => (Forms.convert (encodedAt amplifier (H.family A r i) j).out).out)

theorem limited_fast : Fast Prod.fst (given T.enc)
    (fun z => familyBits (limited A H z.1 z.2)) := by
  simp only [familyBits,limited,List.map_ofFn,Function.comp_def]
  have a := Fast.refl Prod.fst (given T.enc)
  refine Table.ofFn (levels_call A.B a.first) ?_
  intro V f y j src i
  let z := fun v => (⟨(f v).1,(f v).2,j v⟩ : Input A)
  exact (src.first.pair (src.second.pair i)).trans (Fast.pull (signed A H).supply z)

theorem agree {J : ℕ} {W : Type} (P : Fin J → Problem)
    (c : ∀ i, (P i).State → W) (j : Fin J) (y : (Forms.convert (P j)).out.State) :
    unsplit (formulas (fun i => (P i).data)) (Constraint.decode (k := 3) c) j y =
      c j ((Forms.convert (P j)).back y) := rfl

theorem compose {U R : Type} {k : U → R} {x : U → Tape} {J : U → ℕ}
    (P : ∀ z, Fin (J z) → Problem) (j : ∀ z, Fin (J z))
    (c : ∀ z i, (P z i).State → BinarySource.Candidate)
    (h : Supplies k x (fun z => P z (j z)))
    (t : Fast (fun u => k u.1) (Rounds.stateBits x (fun z => P z (j z)))
      (fun u => binary (c u.1 (j u.1) u.2))) :
    Fast (fun u => k u.1)
      (Rounds.stateBits x (fun z => (Forms.convert (P z (j z))).out))
      (fun u => binary (unsplit (formulas (fun i => (P u.1 i).data))
        (Constraint.decode (k := 3) (c u.1)) (j u.1) u.2)) :=
  Forms.machines.withState h (fun z => c z (j z)) binary
    (fun z => unsplit (formulas (fun i => (P z i).data)) (Constraint.decode (k := 3) (c z)) (j z))
    (fun z y => (agree (P z) (c z) (j z) y).symm) t

abbrev SplitInput := Rounds.StateInput (fun z => (Forms.convert (amplified A H amplifier z)).out)

def fromSplit (u : SplitInput A H) :=
  let c := H.family A u.1.ratio u.1.src
  unsplit (formulas (rows amplifier c)) (Constraint.decode (k := 3) (candidate amplifier c))
    u.1.test u.2

theorem fromSplit_fast :
    Fast (fun u => u.1.ratio)
      (Rounds.stateBits (payload A) (fun z => (Forms.convert (amplified A H amplifier z)).out))
      (fun u => binary (fromSplit A H u)) :=
  compose (fun (z : Input A) i => (encodedAt amplifier (H.family A z.ratio z.src) i).out)
    Input.test (fun z => candidate amplifier (H.family A z.ratio z.src))
    (amplified_fast A H Rounds.step) (decoded_fast A H)

theorem limited_uniform : Computes (given T.enc) familyBits (fun z => limited A H z.1 z.2) :=
  Fast.computes (limited_fast A H)

theorem limited_poly (r : Factor) : Poly T.enc familyBits (limited A H r) :=
  fix (f := limited A H) (limited_fast A H) r

include A in
theorem bounded_source :
    ∃ D : Hardware T,
      Computes (given T.enc) familyBits (fun z => limited A D z.1 z.2) ∧
      (∀ r, Poly T.enc familyBits (limited A D r)) ∧
      Fast (fun u => u.1.ratio)
        (Rounds.stateBits (payload A) (fun z => (Forms.convert (amplified A D amplifier z)).out))
        (fun u => binary (fromSplit A D u)) := by
  obtain ⟨D⟩ := hardware A
  exact ⟨D,limited_uniform A D,limited_poly A D,fromSplit_fast A D⟩

end CubicHP.Machine.Stack.Pins
