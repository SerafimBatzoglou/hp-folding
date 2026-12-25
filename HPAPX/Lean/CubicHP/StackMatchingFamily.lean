module

public import CubicHP.StackSelectionInput

/-! Construct each actual matching instance and decode all selections on the original source payload. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Pins

open NPComplete.CookLevin Amplify Normalize Ratios Clause Constraint
variable {T : Task} (A : T.Approximation) (H : Hardware T)

def matched (r : Factor) (i : T.Input) := List.ofFn (fun j =>
  Triples.build (encodedAt amplifier (H.family A r i) j).out)

def matchingBits (d : List Triples.Data) := tableBits (d.map Triples.encode)

theorem matched_at : Triples.Emits Input.ratio (payload A)
    (fun z => Triples.toData (splitAt A H z)) := Triples.emit (signed A H)

theorem matched_fast : Fast Prod.fst (given T.enc)
    (fun z => matchingBits (matched A H z.1 z.2)) := by
  simp only [matchingBits,matched,List.map_ofFn,Function.comp_def]
  have a := Fast.refl Prod.fst (given T.enc)
  refine Table.ofFn (levels_call A.B a.first) ?_
  intro V f y j src i
  let z := fun v => (⟨(f v).1,(f v).2,j v⟩ : Input A)
  exact (src.first.pair (src.second.pair i)).trans (Fast.pull (matched_at A H) z)

def byTokens {J : ℕ} {W : Type} (P : Fin J → Problem)
    (c : ∀ i, (P i).State → W) (j : Fin J) (s : Triples.Selection (P j)) :=
  Clause.decode (fun i => Forms.reduced (P i))
    (unsplit (formulas (fun i => (P i).data)) (Constraint.decode (k := 3) c)) j s

theorem token_agreement {J : ℕ} {W : Type} (P : Fin J → Problem)
    (c : ∀ i, (P i).State → W) (j : Fin J) (s : Triples.Selection (P j)) :
    c j (Triples.recover (P j) s) = byTokens P c j s :=
  (agree P c j (assignment (Forms.reduced (P j)) s)).symm

abbrev MatchInput := Triples.Selected (amplified A H amplifier)
def fromMatching (u : MatchInput A H) :=
  let c := H.family A u.1.ratio u.1.src
  byTokens (fun i => (encodedAt amplifier c i).out) (candidate amplifier c) u.1.test u.2

theorem fromMatching_fast :
    Fast (fun u => u.1.ratio) (Triples.selectionBits (payload A) (amplified A H amplifier))
      (fun u => binary (fromMatching A H u)) := by
  let c := fun z : Input A => H.family A z.ratio z.src
  let p := fun z i => (encodedAt amplifier (c z) i).out
  exact Triples.withSelection (amplified_fast A H Rounds.step)
    (fun z => candidate amplifier (c z) z.test) binary
    (fun z => byTokens (p z) (candidate amplifier (c z)) z.test)
    (fun z => token_agreement (p z) (candidate amplifier (c z)) z.test)
    (decoded_fast A H)

theorem token_map {J n R C : ℕ} (D : Amplifier R C)
    (c : Fin J → Circuit (BinarySource.bits n)) (j : Fin J)
    (s : Triples.Selection (encodedAt D c j).out) :
    byTokens (fun i => (encodedAt D c i).out) (candidate D c) j s =
      Clause.decode (splitFamily (formulas (rows D c)) (edges D c))
        (unsplit (formulas (rows D c)) (Constraint.decode (k := 3) (candidate D c))) j s :=
  rfl

theorem matched_uniform : Computes (given T.enc) matchingBits (fun z => matched A H z.1 z.2) :=
  Fast.computes (matched_fast A H)

theorem matched_poly (r : Factor) : Poly T.enc matchingBits (matched A H r) :=
  fix (f := matched A H) (matched_fast A H) r

include A in
theorem matching_source :
    ∃ D : Hardware T,
      Computes (given T.enc) matchingBits (fun z => matched A D z.1 z.2) ∧
      (∀ r, Poly T.enc matchingBits (matched A D r)) ∧
      Fast (fun u => u.1.ratio) (Triples.selectionBits (payload A) (amplified A D amplifier))
        (fun u => binary (fromMatching A D u)) := by
  obtain ⟨D⟩ := hardware A
  exact ⟨D,matched_uniform A D,matched_poly A D,fromMatching_fast A D⟩

end CubicHP.Machine.Stack.Pins
