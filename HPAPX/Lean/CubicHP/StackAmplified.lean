module

public import CubicHP.StackRoundDecode

/-! Compose both machines with the actual indexed source thresholds, using exactly the manuscript decoder. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Pins

open NPComplete.CookLevin Amplify Ratios Rounds
variable {L C : ℕ} {D : Amplifier L C}
  {T : Task} (A : T.Approximation) (H : Hardware T)

def amplified (D : Amplifier L C) (z : Input A) :=
  (encodedAt D (H.family A z.ratio z.src) z.test).out

theorem amplified_fast (d : Machines D.step) :
    Supplies Input.ratio (payload A) (amplified A H D) :=
  (iterate d).map (p := problem A H) (supply A H)

theorem amplified_table (d : Machines D.step) :
    Table Prod.fst (given T.enc) (fun z => List.ofFn (fun j =>
      problemBits (encodedAt D (H.family A z.1 z.2) j).out)) := by
  have a := Fast.refl Prod.fst (given T.enc)
  refine Table.ofFn (levels_call A.B a.first) ?_
  intro V f y j src i
  let z := fun v => (⟨(f v).1,(f v).2,j v⟩ : Input A)
  exact (src.first.pair (src.second.pair i)).trans (Fast.pull (amplified_fast A H d) z)

abbrev After (D : Amplifier L C) := (z : Input A) × (amplified A H D z).State
def afterBits (D : Amplifier L C) (u : After A H D) :=
  pairBits (payload A u.1) (binary (List.ofFn u.2))

theorem amplified_candidate (d : Machines D.step) :
    Fast (fun u => u.1.ratio) (afterBits A H D)
      (fun u => binary (candidate D (H.family A u.1.ratio u.1.src) u.1.test u.2)) := by
  have h := Fast.refl (fun u : After A H D => u.1.ratio) (afterBits A H D)
  have p : Supplies (fun u : After A H D => u.1.ratio) (afterBits A H D)
      (fun u => problem A H u.1) := h.first.trans (Fast.pull (supply A H) Sigma.fst)
  have y := (iterate d).back p Sigma.snd h.second
  exact recovery A H (z := Sigma.fst) h.first
    (fun u => (D.amplify (problem A H u.1)).back u.2) y

theorem fixed_programs (h : Machines Normalize.amplifier.step) :
    Supplies Input.ratio (payload A) (amplified A H Normalize.amplifier) ∧
    Fast (fun u => u.1.ratio) (afterBits A H Normalize.amplifier)
      (fun u => binary (candidate Normalize.amplifier
        (H.family A u.1.ratio u.1.src) u.1.test u.2)) :=
  ⟨amplified_fast A H h,amplified_candidate A H h⟩

end CubicHP.Machine.Stack.Pins
